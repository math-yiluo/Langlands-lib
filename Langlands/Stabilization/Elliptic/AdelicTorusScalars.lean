import Langlands.Stabilization.Elliptic.AdelicTorusLocalization
import Langlands.Galois.RestrictedRamification.Localization
import Langlands.ClassFieldTheory.Global.IdeleLocalInjectivity
import Langlands.Global.AdelicFunctoriality.CompletedRamification

/-! # Interpolation on the finite Galois orbits of the adelic projections -/

noncomputable section

universe u

namespace Langlands.Stabilization.Elliptic.AdelicLocalization

open NumberField IsDedekindDomain Filter Galois Global Global.AdelicFunctoriality
open scoped TensorProduct Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable (F : Type u) [Field F] [NumberField F]

abbrev FinPl := HeightOneSpectrum (𝓞 F)
abbrev Pl := FinPl F ⊕ NumberField.InfinitePlace F

/-- The completion, retaining also the complex places. -/
def K : Pl F → Type u
  | .inl v => v.adicCompletion F
  | .inr v => v.Completion

instance placeField : ∀ p, Field (K F p)
  | .inl v => inferInstanceAs (Field (v.adicCompletion F))
  | .inr v => inferInstanceAs (Field v.Completion)

instance placeAlgebra : ∀ p, Algebra F (K F p)
  | .inl v => inferInstanceAs (Algebra F (v.adicCompletion F))
  | .inr v => inferInstanceAs (Algebra F v.Completion)

instance (p : Pl F) : CharZero (K F p) :=
  charZero_of_injective_algebraMap (algebraMap F (K F p)).injective

abbrev Ω (p : Pl F) := AlgebraicClosure (K F p)
abbrev Γ (p : Pl F) := Gal(Ω F p/K F p)

def project : ∀ p, Adeles F →ₐ[F] K F p
  | .inl v => adeleFiniteEvaluation F v
  | .inr v => adeleInfiniteEvaluation F v

def emb : ∀ p, AlgebraicClosure F →ₐ[F] Ω F p
  | .inl v => (PlaceEmbeddings.standard F).finite v
  | .inr v => (PlaceEmbeddings.standard F).infinite v

abbrev down (p : Pl F) := decompositionMonoidHom (K F p) (emb F p)

variable (E : Type u) [Field E] [NumberField E] [Algebra F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]

/-- The chosen embedding restricted to the finite level. -/
def j (p : Pl F) : E →ₐ[F] Ω F p :=
  (emb F p).comp (IsScalarTower.toAlgHom F E (AlgebraicClosure F))

abbrev above (v : FinPl F) : FinPl E :=
  (placeOfAlgHom (v := v) (j F E (.inl v))).1

instance above_liesOver (v : FinPl F) : (above F E v).asIdeal.LiesOver v.asIdeal :=
  (placeOfAlgHom (v := v) (j F E (.inl v))).2

abbrev inc (v : FinPl F) : (above F E v).adicCompletion E →ₐ[v.adicCompletion F]
    AlgebraicClosure (v.adicCompletion F) := completionEmbeddingOfAlgHom (v := v) (j F E (.inl v))

/-- Image of the valuation ring of the completion selected by the embedding. -/
def integers (v : FinPl F) : Subring (Ω F (.inl v)) :=
  ((above F E v).adicCompletionIntegers E).toSubring.map (inc F E v).toRingHom

theorem above_cofinite {P : FinPl E → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v in cofinite, P (above F E v) := by
  refine eventually_cofinite.mpr (((eventually_cofinite.mp h).image
    (ClassFieldTheory.Global.placeBelow F)).subset ?_)
  exact fun v hv => ⟨above F E v, hv, ClassFieldTheory.Global.placeBelow_eq v _⟩

theorem eventually_j (a : E) : ∀ᶠ v in cofinite, j F E (.inl v) a ∈ integers F E v := by
  have h : ∀ᶠ w : FinPl E in cofinite,
      algebraMap E (w.adicCompletion E) a ∈ w.adicCompletionIntegers E :=
    (algebraMap E (Adeles E) a).2.2
  filter_upwards [above_cofinite F E h] with v hv
  exact ⟨_, hv, completionEmbeddingOfAlgHom_algebraMap (v := v) (j F E (.inl v)) a⟩

theorem mem_integers_iff (v : FinPl F) (x : v.adicCompletion F) :
    algebraMap (K F (.inl v)) (Ω F (.inl v)) x ∈ integers F E v ↔
      x ∈ v.adicCompletionIntegers F := by
  rw [← FiniteExtension.completionMap_mem_integers_iff v (above F E v)]
  constructor
  · rintro ⟨y, hy, he⟩
    have h : y = FiniteExtension.completionMap v (above F E v) x :=
      (inc F E v).injective (he.trans ((inc F E v).commutes x).symm)
    exact h ▸ hy
  · intro hx
    exact ⟨_, hx, (inc F E v).commutes x⟩

variable [IsGalois F E]

abbrev d (p : Pl F) : Γ F p →* Gal(E/F) :=
  (AlgEquiv.restrictNormalHom E).comp (down F p)

omit [NumberField E] in
theorem d_apply (p : Pl F) (τ : Γ F p) (x : E) :
    j F E p (d F E p τ x) = τ (j F E p x) := by
  change emb F p (algebraMap E _ ((down F p τ).restrictNormal E x)) = _
  rw [AlgEquiv.restrictNormal_commutes]
  exact decompositionMonoidHom_apply _ _ _

/-- Evaluation of the conjugate indexed by `g`. -/
def atPlace (p : Pl F) (g : Gal(E/F)) : E ⊗[F] Adeles F →ₐ[F] Ω F p :=
  Algebra.TensorProduct.lift ((j F E p).comp g.toAlgHom)
    ((IsScalarTower.toAlgHom F (K F p) (Ω F p)).comp (project F p)) (fun _ _ => Commute.all _ _)

omit [NumberField E] [IsGalois F E] in
theorem atPlace_tmul (p : Pl F) (g : Gal(E/F)) (x : E) (y : Adeles F) :
    atPlace F E p g (x ⊗ₜ[F] y) =
      j F E p (g x) * algebraMap (K F p) (Ω F p) (project F p y) := rfl

omit [IsGalois F E] in
theorem eventually_atPlace (x : E ⊗[F] Adeles F) (g : Gal(E/F)) :
    ∀ᶠ v in cofinite, atPlace F E (.inl v) g x ∈ integers F E v := by
  induction x with
  | tmul a b =>
    have hb : ∀ᶠ v : FinPl F in cofinite, b.2 v ∈ v.adicCompletionIntegers F := b.2.2
    filter_upwards [eventually_j F E (g a), hb] with v ha hv
    exact (integers F E v).mul_mem ha ((mem_integers_iff F E v (b.2 v)).mpr hv)
  | add x y hx hy =>
    filter_upwards [hx, hy] with v h k
    rw [map_add]
    exact (integers F E v).add_mem h k

section Matrix

open Matrix

variable [DecidableEq Gal(E/F)]

omit [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)] in
private theorem orthogonal (b : Module.Basis (Fin (Module.finrank F E)) F E) (g h : Gal(E/F)) :
    ∑ i, g (b i) * h (b.traceDual i) = if g = h then 1 else 0 := by
  let M : Matrix Gal(E/F) (Fin (Module.finrank F E)) E := Matrix.of fun s i => s (b i)
  let N : Matrix (Fin (Module.finrank F E)) Gal(E/F) E := Matrix.of fun i s => s (b.traceDual i)
  have hNM : N * M = 1 := by
    ext i k
    simp only [Matrix.mul_apply, M, N, Matrix.of_apply, Matrix.one_apply]
    simp_rw [← map_mul, ← trace_eq_sum_automorphisms, Module.Basis.trace_traceDual_mul]
    simp [eq_comm]
  have hc : Fintype.card Gal(E/F) = Fintype.card (Fin (Module.finrank F E)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hMN : M * N = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ E hc).mpr hNM
  exact (congrArg (fun U => U g h) hMN).trans (Matrix.one_apply)

end Matrix

omit [NumberField E] [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  [IsGalois F E] in
private theorem split_tensor (b : Module.Basis (Fin (Module.finrank F E)) F E)
    (x : E ⊗[F] Adeles F) : ∃ y : Fin (Module.finrank F E) → Adeles F,
      x = ∑ i, b i ⊗ₜ[F] y i := by
  induction x with
  | tmul a c =>
    refine ⟨fun i => b.repr a i • c, ?_⟩
    simp_rw [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, b.sum_repr]
  | add _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨fun i => u i + v i, by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩

/-- All conjugate projections together are faithful. -/
theorem atPlace_ext {x y : E ⊗[F] Adeles F}
    (h : ∀ p g, atPlace F E p g x = atPlace F E p g y) : x = y := by
  classical
  let b := Module.finBasis F E
  obtain ⟨c, hc⟩ := split_tensor F E b (x - y)
  have hc0 (p : Pl F) (i : Fin (Module.finrank F E)) : project F p (c i) = 0 := by
    let u := algebraMap (K F p) (Ω F p)
    have hz (g : Gal(E/F)) : ∑ k, j F E p (g (b k)) * u (project F p (c k)) = 0 := by
      have := congrArg (atPlace F E p g) hc
      rw [map_sub, h p g, sub_self, map_sum] at this
      exact this.symm
    apply u.injective
    rw [map_zero]
    have hsum : ∑ g : Gal(E/F), j F E p (g (b.traceDual i)) *
        (∑ k, j F E p (g (b k)) * u (project F p (c k))) = 0 := by simp [hz]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul] at hsum
    rw [Finset.sum_comm] at hsum
    simp_rw [← Finset.sum_mul, ← map_sum, ← trace_eq_sum_automorphisms,
      Module.Basis.trace_traceDual_mul] at hsum
    simpa using hsum
  have he (i) : c i = 0 := by
    apply Prod.ext
    · exact funext fun v => hc0 (.inr v) i
    · exact Subtype.ext (funext fun v => hc0 (.inl v) i)
  exact sub_eq_zero.mp (hc.trans (by simp [he]))

private theorem descend (f : ∀ p, Gal(E/F) → Ω F p)
    (he : ∀ p (τ : Γ F p) g, τ (f p g) = f p (d F E p τ * g))
    (hi : ∀ᶠ v in cofinite, ∀ g, f (.inl v) g ∈ integers F E v) (a : E) :
    ∃ y : Adeles F, ∀ p, algebraMap (K F p) (Ω F p) (project F p y) =
      ∑ g : Gal(E/F), j F E p (g a) * f p g := by
  classical
  let c (p : Pl F) := ∑ g : Gal(E/F), j F E p (g a) * f p g
  have hc (p) : c p ∈ Set.range (algebraMap (K F p) (Ω F p)) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    dsimp only [c]
    rw [map_sum]
    simp_rw [map_mul, he, ← d_apply, ← AlgEquiv.mul_apply]
    exact Equiv.sum_comp (Equiv.mulLeft (d F E p τ)) (fun g => j F E p (g a) * f p g)
  choose y hy using hc
  have hyi : ∀ᶠ v : FinPl F in cofinite, y (.inl v) ∈ v.adicCompletionIntegers F := by
    have ha : ∀ᶠ v in cofinite, ∀ g : Gal(E/F), j F E (.inl v) (g a) ∈ integers F E v :=
      eventually_all.mpr fun g => eventually_j F E (g a)
    filter_upwards [ha, hi] with v hv hw
    apply (mem_integers_iff F E v _).mp
    rw [hy]
    exact (integers F E v).sum_mem fun g _ => (integers F E v).mul_mem (hv g) (hw g)
  refine ⟨⟨fun v => y (.inr v), ⟨fun v => y (.inl v), hyi⟩⟩, ?_⟩
  rintro (v | v)
  · exact hy (.inl v)
  · exact hy (.inr v)

/-- Interpolate all conjugate local values of an adelic tensor. -/
theorem atPlace_glue (f : ∀ p, Gal(E/F) → Ω F p)
    (he : ∀ p (τ : Γ F p) g, τ (f p g) = f p (d F E p τ * g))
    (hi : ∀ᶠ v in cofinite, ∀ g, f (.inl v) g ∈ integers F E v) :
    ∃ x : E ⊗[F] Adeles F, ∀ p g, atPlace F E p g x = f p g := by
  classical
  let b := Module.finBasis F E
  choose y hy using fun i => descend F E f he hi (b.traceDual i)
  refine ⟨∑ i, b i ⊗ₜ[F] y i, fun p g => ?_⟩
  rw [map_sum]
  simp_rw [atPlace_tmul, hy, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum, orthogonal F E b]
  simp

open ClassFieldTheory.Global

abbrev Z := ULift.{u} ℤ
abbrev IU (v : FinPl F) := Additive (localUnits (above F E v))

def unitLinear {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    Additive Aˣ →ₗ[Z.{u}] Additive Bˣ :=
  (Units.map f.toMonoidHom).toAdditive.toIntLinearMap.restrictScalars Z.{u}

def uInc (v : FinPl F) : IU F E v →ₗ[Z.{u}] Additive (Ω F (.inl v))ˣ :=
  unitLinear (inc F E v).toRingHom ∘ₗ
    (localUnits (above F E v)).subtype.toAdditive.toIntLinearMap.restrictScalars Z.{u}

abbrev uAt (p : Pl F) (g : Gal(E/F)) := unitLinear (atPlace F E p g).toRingHom
abbrev uAct (p : Pl F) (τ : Γ F p) := unitLinear τ.toAlgHom.toRingHom

omit [IsGalois F E] in
theorem uInc_injective (v : FinPl F) : Function.Injective (uInc F E v) := by
  intro x y h
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  exact (inc F E v).injective (congrArg (fun z : Additive (Ω F (.inl v))ˣ => z.toMul.val) h)

omit [IsGalois F E] in
theorem mem_uInc (v : FinPl F) (x : Additive (Ω F (.inl v))ˣ) :
    x ∈ LinearMap.range (uInc F E v) ↔
      (x.toMul : Ω F (.inl v)) ∈ integers F E v ∧
      (x.toMul⁻¹ : (Ω F (.inl v))ˣ).val ∈ integers F E v := by
  constructor
  · rintro ⟨a, rfl⟩
    have h := (mem_localUnits_iff _ _).mp a.toMul.2
    have hi := (mem_localUnits_iff _ _).mp (inv_mem a.toMul.2)
    exact ⟨⟨_, h.le, rfl⟩, ⟨_, hi.le, rfl⟩⟩
  · rintro ⟨⟨y, hy, ey⟩, ⟨z, hz, ez⟩⟩
    have he : y * z = 1 := by
      apply (inc F E v).injective
      rw [map_mul, map_one]
      exact (congrArg₂ (· * ·) ey ez).trans (Units.mul_inv x.toMul)
    have hu : Valued.v y = 1 := by
      apply le_antisymm hy
      by_contra! h
      have hlt : Valued.v y * Valued.v z < 1 := mul_lt_one_of_lt_of_le h hz
      rw [← map_mul, he, map_one] at hlt
      exact lt_irrefl _ hlt
    refine ⟨Additive.ofMul ⟨⟨y, z, he, (mul_comm _ _).trans he⟩,
      (mem_localUnits_iff _ _).mpr hu⟩, ?_⟩
    exact Additive.toMul.injective (Units.ext ey)

omit [IsGalois F E] in
theorem eventually_uAt (x : Additive (E ⊗[F] Adeles F)ˣ) (g : Gal(E/F)) :
    ∀ᶠ v in cofinite, uAt F E (.inl v) g x ∈ LinearMap.range (uInc F E v) := by
  filter_upwards [eventually_atPlace F E x.toMul.val g,
    eventually_atPlace F E (x.toMul⁻¹).val g] with v h k
  exact (mem_uInc F E v _).mpr ⟨h, k⟩

theorem uAt_ext {x y : Additive (E ⊗[F] Adeles F)ˣ}
    (h : ∀ p g, uAt F E p g x = uAt F E p g y) : x = y := by
  apply Additive.toMul.injective
  apply Units.ext
  exact atPlace_ext F E fun p g => congrArg (fun z : Additive (Ω F p)ˣ => z.toMul.val) (h p g)

/-- Interpolation for units, using scalar interpolation also on the inverses. -/
theorem uAt_glue (f : ∀ p, Gal(E/F) → Additive (Ω F p)ˣ)
    (he : ∀ p (τ : Γ F p) g, uAct F p τ (f p g) = f p (d F E p τ * g))
    (hi : ∀ᶠ v in cofinite, ∀ g, f (.inl v) g ∈ LinearMap.range (uInc F E v)) :
    ∃ x : Additive (E ⊗[F] Adeles F)ˣ, ∀ p g, uAt F E p g x = f p g := by
  obtain ⟨x, hx⟩ := atPlace_glue F E (fun p g => (f p g).toMul.val)
    (fun p τ g => congrArg (fun z : Additive (Ω F p)ˣ => z.toMul.val) (he p τ g))
    (hi.mono fun v hv g => ((mem_uInc F E v _).mp (hv g)).1)
  obtain ⟨y, hy⟩ := atPlace_glue F E (fun p g => ((f p g).toMul⁻¹).val)
    (fun p τ g => congrArg (fun z : Additive (Ω F p)ˣ => (z.toMul⁻¹).val) (he p τ g))
    (hi.mono fun v hv g => ((mem_uInc F E v _).mp (hv g)).2)
  have hxy : x * y = 1 := by
    apply atPlace_ext F E
    intro p g
    rw [map_mul, map_one, hx, hy]
    exact Units.mul_inv _
  refine ⟨Additive.ofMul ⟨x, y, hxy, (mul_comm _ _).trans hxy⟩, ?_⟩
  exact fun p g => Additive.toMul.injective (Units.ext (hx p g))

end Langlands.Stabilization.Elliptic.AdelicLocalization
