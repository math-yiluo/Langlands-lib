import Langlands.Endoscopy.Rigid.Gerbe
import Langlands.Galois.RestrictedRamification.PlaceEmbeddings
import Mathlib.Topology.Instances.AddCircle.Defs

/-! # Characters of the finite levels of the global rigid band

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
representations*, §3.3 and Lemma 3.4.1. We use the coordinates
`φ(v, θ) = f(θ, θ • v̇)` and extend by zero off the finite set of places.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField IsDedekindDomain Galois

universe u

variable (F : Type u) [Field F] [NumberField F]

/-- Infinite and finite places, in that order. -/
abbrev Place := InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F)

variable {F}

/-- The completion of the number field at a place. -/
def Completion : Place F → Type u
  | .inl w => w.Completion
  | .inr v => v.adicCompletion F

instance : (v : Place F) → Field (Completion v)
  | .inl w => inferInstanceAs (Field w.Completion)
  | .inr v => inferInstanceAs (Field (v.adicCompletion F))

instance : (v : Place F) → Algebra F (Completion v)
  | .inl w => inferInstanceAs (Algebra F w.Completion)
  | .inr v => inferInstanceAs (Algebra F (v.adicCompletion F))

instance (v : Place F) : CharZero (Completion v) :=
  charZero_of_injective_algebraMap (algebraMap F (Completion v)).injective

variable (ι : PlaceEmbeddings F (AlgebraicClosure F))

/-- The lift of a place represented by its chosen embedding of closures. -/
def embedding : (v : Place F) → AlgebraicClosure F →ₐ[F] AlgebraicClosure (Completion v)
  | .inl w => ι.infinite w
  | .inr v => ι.finite v

/-- The decomposition map for the chosen lift of `v`. -/
def decomp (v : Place F) : Gal(AlgebraicClosure (Completion v)/Completion v) →ₜ*
    Gal(AlgebraicClosure F/F) := decompositionHom _ (embedding ι v)

variable (F) in
/-- Finite Galois level, exponent and finite set of places. The construction of
characters makes sense before imposing the arithmetic conditions of §3.3. -/
structure Index where
  level : Level F (AlgebraicClosure F)
  places : Finset (Place F)

namespace Index

variable (i : Index F)

/-- Enlarge the field and set of places, and pass to a multiple of the exponent. -/
instance : LE (Index F) := ⟨fun i j => i.level ≤ j.level ∧ i.places ⊆ j.places⟩

/-- The finite local level associated to a global one and a lift of `v`. -/
def atPlace (v : Place F) : Level (Completion v) (AlgebraicClosure (Completion v)) where
  subgroup := ⟨OpenSubgroup.comap (decomp ι v).toMonoidHom (decomp ι v).continuous
    i.level.subgroup.toOpenSubgroup, i.level.subgroup.isNormal'.comap _⟩
  order := i.level.order

/-- Inclusion of the local finite Galois group in the global one. -/
def incl (v : Place F) : (i.atPlace ι v).Quot →* i.level.Quot :=
  QuotientGroup.map _ _ (decomp ι v).toMonoidHom le_rfl

theorem incl_injective (v : Place F) : Function.Injective (i.incl ι v) := by
  refine (injective_iff_map_eq_one _).2 ?_
  intro x hx
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
  exact (QuotientGroup.eq_one_iff _).mpr ((QuotientGroup.eq_one_iff (decomp ι v σ)).mp hx)

variable {i} {j k : Index F}

theorem atPlace_le (h : i ≤ j) (v : Place F) : i.atPlace ι v ≤ j.atPlace ι v :=
  ⟨fun _ hx => h.1.1 hx, h.1.2⟩

theorem quotMap_incl (h : i ≤ j) (v : Place F) (τ : (j.atPlace ι v).Quot) :
    quotMap h.1 (j.incl ι v τ) = i.incl ι v (quotMap (atPlace_le ι h v) τ) := by
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective τ
  rfl

end Index

variable (i : Index F)

/-- `M_{E,Ṡ_E,N}` in the coordinates of Lemma 3.4.1. -/
def characters : AddSubgroup (Place F → i.level.Quot → AddCircle (1 : ℚ)) where
  carrier := {φ | (∀ v, v ∉ i.places → ∀ θ, φ v θ = 0) ∧
    (∀ v θ, (i.level.order : ℕ) • φ v θ = 0) ∧
    (∀ v θ, ∑ τ : (i.atPlace ι v).Quot, φ v (θ * i.incl ι v τ) = 0) ∧
    (∀ θ, ∑ v ∈ i.places, φ v θ = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro φ ψ ⟨a, b, c, d⟩ ⟨e, f, g, h⟩
    refine ⟨fun v hv θ => ?_, fun v θ => ?_, fun v θ => ?_, fun θ => ?_⟩
    · simp only [Pi.add_apply, a v hv, e v hv, add_zero]
    · simp only [Pi.add_apply, smul_add, b, f, add_zero]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, c, g, add_zero]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, d, h, add_zero]
  neg_mem' := by
    rintro φ ⟨a, b, c, d⟩
    refine ⟨fun v hv θ => ?_, fun v θ => ?_, fun v θ => ?_, fun θ => ?_⟩
    · simp only [Pi.neg_apply, a v hv, neg_zero]
    · simp only [Pi.neg_apply, smul_neg, b, neg_zero]
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib, c, neg_zero]
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib, d, neg_zero]

/-- The finite character group of the global level. -/
abbrev M := ↥(characters ι i)

instance : Finite (M ι i) := by
  let T := {x : AddCircle (1 : ℚ) // (i.level.order : ℕ) • x = 0}
  have : Finite T := (AddCircle.finite_torsion (1 : ℚ) i.level.order.pos).to_subtype
  let restrict : M ι i → (↥i.places → i.level.Quot → T) :=
    fun φ v θ => ⟨φ.val v θ, φ.property.2.1 v θ⟩
  apply Finite.of_injective restrict
  intro φ ψ h
  ext v θ
  by_cases hv : v ∈ i.places
  · exact congrArg Subtype.val (congrFun (congrFun h ⟨v, hv⟩) θ)
  · exact (φ.property.1 v hv θ).trans (ψ.property.1 v hv θ).symm

instance : DistribMulAction Gal(AlgebraicClosure F/F) (M ι i) where
  smul σ φ := ⟨fun v θ => φ.val v (σ⁻¹ • θ), by
    refine ⟨fun v hv θ => φ.property.1 v hv _, fun v θ => φ.property.2.1 v _,
      fun v θ => ?_, fun θ => φ.property.2.2.2 _⟩
    have assoc (x : i.level.Quot) : σ⁻¹ • (θ * x) = (σ⁻¹ • θ) * x := by
      obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective θ
      obtain ⟨ρ, rfl⟩ := QuotientGroup.mk_surjective x
      exact congrArg (QuotientGroup.mk' _) (mul_assoc σ⁻¹ τ ρ).symm
    simp only [assoc, φ.property.2.2.1]⟩
  one_smul φ := by
    ext v θ
    change φ.val v ((1 : Gal(AlgebraicClosure F/F))⁻¹ • θ) = _
    rw [inv_one, one_smul]
  mul_smul σ τ φ := by
    ext v θ
    change φ.val v ((σ * τ)⁻¹ • θ) = φ.val v (τ⁻¹ • σ⁻¹ • θ)
    rw [mul_inv_rev, mul_smul]
  smul_add _ _ _ := rfl
  smul_zero _ := rfl

variable {ι i} {j k : Index F}

theorem M.smul_val (σ : Gal(AlgebraicClosure F/F)) (φ : M ι i) (v : Place F)
    (θ : i.level.Quot) : (σ • φ).val v θ = φ.val v (σ⁻¹ • θ) := rfl

/-- Every fibre of the finite quotient map has the same size. -/
private theorem sum_pullback {K L : Type u} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] {a b : Level K L} (h : a ≤ b) (f : a.Quot → AddCircle (1 : ℚ))
    (hf : ∑ x, f x = 0) : ∑ y, f (quotMap h y) = 0 := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (quotMap h)]
  calc
    _ = ∑ x, (fibre h 1).card • f x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← card_fibre h x 1, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun y hy => congrArg f ((mem_fibre h x y).mp hy)
    _ = 0 := by rw [← Finset.smul_sum, hf, smul_zero]

variable (ι) in
/-- Character transition of §3.3 in the coordinates of Lemma 3.4.1. -/
def inflate (h : i ≤ j) : M ι i →+ M ι j where
  toFun φ := ⟨fun v θ => φ.val v (quotMap h.1 θ), by
    refine ⟨fun v hv θ => φ.property.1 v (fun h' => hv (h.2 h')) _, fun v θ => ?_,
      fun v θ => ?_, fun θ => ?_⟩
    · obtain ⟨m, hm⟩ := h.1.2
      rw [hm, mul_comm, mul_smul, φ.property.2.1, smul_zero]
    · simp only [map_mul, Index.quotMap_incl ι h v]
      exact sum_pullback (Index.atPlace_le ι h v)
        (fun τ => φ.val v (quotMap h.1 θ * i.incl ι v τ)) (φ.property.2.2.1 v _)
    · rw [← Finset.sum_subset h.2 (fun v _ hv => φ.property.1 v hv _)]
      exact φ.property.2.2.2 _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem inflate_apply (h : i ≤ j) (φ : M ι i) (v : Place F) (θ : j.level.Quot) :
    (inflate ι h φ).val v θ = φ.val v (quotMap h.1 θ) := rfl

theorem inflate_injective (h : i ≤ j) : Function.Injective (inflate ι h) := by
  intro φ ψ hφ
  ext v θ
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective θ
  exact congrArg (fun x : M ι j => x.val v σ) hφ

theorem inflate_smul (h : i ≤ j) (σ : Gal(AlgebraicClosure F/F)) (φ : M ι i) :
    inflate ι h (σ • φ) = σ • inflate ι h φ := by
  ext v θ
  rw [inflate_apply, M.smul_val, M.smul_val, inflate_apply, quotMap_smul]

theorem inflate_trans (h : i ≤ j) (h' : j ≤ k) (h'' : i ≤ k) (φ : M ι i) :
    inflate ι h' (inflate ι h φ) = inflate ι h'' φ := by
  ext v θ
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective θ
  rfl

section Local

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]

/-- The local augmentation kernel `I_{E_v/F_v,N}` in `ℚ/ℤ` coordinates. -/
def augmentation (a : Level K L) : AddSubgroup (a.Quot → AddCircle (1 : ℚ)) where
  carrier := {f | (∀ τ, (a.order : ℕ) • f τ = 0) ∧ ∑ τ, f τ = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨fun τ => by simp [smul_add, hf, hg], by simp [Finset.sum_add_distrib, hf', hg']⟩
  neg_mem' := by
    rintro f ⟨hf, hf'⟩
    exact ⟨fun τ => by simp [hf], by simp [Finset.sum_neg_distrib, hf']⟩

/-- The transition on local characters is pullback in `ℚ/ℤ`. -/
def localInflate {a b : Level K L} (h : a ≤ b) : augmentation a →+ augmentation b where
  toFun f := ⟨fun τ => f.val (quotMap h τ), fun τ => by
    obtain ⟨m, hm⟩ := h.2
    rw [hm, mul_comm, mul_smul, f.property.1, smul_zero], sum_pullback h _ f.property.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

end Local

variable (ι i) in
/-- Restriction to the chosen decomposition subgroup, extended by zero for `v ∉ S`. -/
def localize (v : Place F) : M ι i →+ augmentation (i.atPlace ι v) where
  toFun φ := ⟨fun τ => φ.val v (i.incl ι v τ), fun _ => φ.property.2.1 v _, by
    simpa only [one_mul] using φ.property.2.2.1 v 1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem localize_outside (v : Place F) (hv : v ∉ i.places) (φ : M ι i) :
    localize ι i v φ = 0 := Subtype.ext (funext fun _ => φ.property.1 v hv _)

theorem localize_inflate (h : i ≤ j) (v : Place F) (φ : M ι i) :
    localize ι j v (inflate ι h φ) =
      localInflate (Index.atPlace_le ι h v) (localize ι i v φ) :=
  Subtype.ext (funext fun τ => congrArg (φ.val v) (Index.quotMap_incl ι h v τ))

theorem localize_smul (v : Place F) (σ : Gal(AlgebraicClosure (Completion v)/Completion v))
    (φ : M ι i) (τ : (i.atPlace ι v).Quot) :
    (localize ι i v (decomp ι v σ • φ)).val τ = (localize ι i v φ).val (σ⁻¹ • τ) := by
  obtain ⟨ρ, rfl⟩ := QuotientGroup.mk_surjective τ
  change φ.val v ((decomp ι v σ)⁻¹ • ((decomp ι v ρ : Gal(AlgebraicClosure F/F)) : i.level.Quot)) =
    φ.val v ((decomp ι v (σ⁻¹ * ρ) : Gal(AlgebraicClosure F/F)) : i.level.Quot)
  rw [map_mul, map_inv]
  rfl

end Langlands.Endoscopy.Rigid.Global
