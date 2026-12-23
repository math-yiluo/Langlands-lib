import Langlands.Endoscopy.Rigid.ClassMap.Injective
import Langlands.Endoscopy.Rigid.ArchimedeanGalois
import Langlands.Cohomology.Profinite.Comparison.TwoCocycles
import Langlands.Cohomology.Profinite.OpenNormal

/-! # Surjectivity of `ξ* : Hom(u, Z)^Γ → H²(Γ, Z)`

Kaletha, *Rigid inner forms of real and p-adic groups*, Proposition 3.2 (surjectivity). A
preimage of the class of a `2`-cocycle `c` with values in the finite module `A` is built at one
finite level `u_{E/F,n}`: the invariants `λ(χ)` of `χ ∘ c` for the Galois-equivariant characters
`χ` vanish on norms, so they are realised by an element `β ∈ A`, and the homomorphism
`u_{E/F,n} → A` induced from `μ_n → A`, `ζ ↦ β`, does the job, given a coboundary criterion by
characters (taken as a hypothesis of `classMap_surjective`).
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

theorem units_smul_eq_map (σ : K ≃ₐ[F] K) (y : Kˣ) : σ • y = Units.map (σ : K →* K) y := rfl

section Helpers

theorem isLocallyConstant_pi_of_forall {X ι Y : Type*} [TopologicalSpace X] [Finite ι]
    {f : X → ι → Y} (hf : ∀ j, IsLocallyConstant fun x => f x j) : IsLocallyConstant f :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    (Filter.eventually_all.2 fun j => (hf j).eventually_eq x).mono fun _ h => funext h

theorem isLocallyConstant_prod_of_forall {X ι M : Type*} [TopologicalSpace X] [Fintype ι]
    [CommMonoid M] {f : ι → X → M} (hf : ∀ j, IsLocallyConstant (f j)) :
    IsLocallyConstant fun x => ∏ j, f j x :=
  (isLocallyConstant_pi_of_forall (f := fun x j => f j x) hf).comp fun g => ∏ j, g j

/-- For `n • q = 0` in `ℚ/ℤ`, `q` is the class of `k/n` for a natural number `k`. -/
theorem exists_nat_rationalClass_eq {n : ℕ} (hn : 0 < n) {q : RationalModIntegers}
    (hq : n • q = 0) : ∃ k : ℕ, rationalClass ((k : ℚ) / n) = q := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
  have h1 : rationalClass ((n : ℚ) * r) = 0 := by
    rw [← nsmul_eq_mul, map_nsmul]
    exact hq
  obtain ⟨m, hm⟩ :=
    (Langlands.ClassFieldTheory.Global.FundamentalClass.rationalClass_eq_zero_iff _).mp h1
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨(m % n).toNat, ?_⟩
  have hmod : (((m % n).toNat : ℕ) : ℤ) = m % n := Int.toNat_of_nonneg (Int.emod_nonneg m hn')
  have hq' : ((((m % n).toNat : ℕ) : ℚ)) = ((m % n : ℤ) : ℚ) := by exact_mod_cast hmod
  have hr : r = (m : ℚ) / n := by rw [hm]; field_simp
  change rationalClass _ = rationalClass r
  rw [← sub_eq_zero, ← map_sub,
    Langlands.ClassFieldTheory.Global.FundamentalClass.rationalClass_eq_zero_iff]
  refine ⟨-(m / n), ?_⟩
  rw [hq', hr, Int.emod_def]
  push_cast
  field_simp
  ring

/-- If `a/n` and `b/n` have the same class in `ℚ/ℤ` and `ζ^n = 1`, then `ζ^a = ζ^b`. -/
theorem pow_eq_pow_of_rationalClass_eq {M : Type*} [Group M] {n : ℕ} (hn : 0 < n) {ζ : M}
    (hζ : ζ ^ n = 1) {a b : ℕ}
    (h : rationalClass ((a : ℚ) / n) = rationalClass ((b : ℚ) / n)) : ζ ^ a = ζ ^ b := by
  rw [← sub_eq_zero, ← map_sub] at h
  obtain ⟨k, hk⟩ :=
    (Langlands.ClassFieldTheory.Global.FundamentalClass.rationalClass_eq_zero_iff _).mp h
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (a : ℤ) = b + n * k := by
    have : (a : ℚ) = b + n * k := by rw [hk]; field_simp; ring
    exact_mod_cast this
  have h3 : ζ ^ (a : ℤ) = ζ ^ (b : ℤ) := by
    rw [h2, zpow_add, zpow_mul, zpow_natCast ζ n, hζ, one_zpow, mul_one]
  exact_mod_cast h3

end Helpers

section Invariant

variable [IsGalois F K] {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}

theorem unitsCocycleFunction_add (x y : cocycles (unitsModule F K) 2) :
    cocycleFunction (unitsModule F K) (x + y) =
      cocycleFunction (unitsModule F K) x + cocycleFunction (unitsModule F K) y := by
  simp only [cocycleFunction, map_add]
  rfl

theorem unitsCocycleFunction_neg (x : cocycles (unitsModule F K) 2) :
    cocycleFunction (unitsModule F K) (-x) = -cocycleFunction (unitsModule F K) x := by
  simp only [cocycleFunction, map_neg]
  rfl

/-- The invariant of a `2`-cocycle is unique. -/
theorem HasInvariant.unique {f : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} {q q' : RationalModIntegers}
    (h : HasInvariant inv f q) (h' : HasInvariant inv f q') : q = q' := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  rw [cocycles_ext (hc.trans hc'.symm)]

theorem HasInvariant.mul_of_add (hadd : ∀ x y, inv (x + y) = inv x + inv y)
    {f g : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} {q q' : RationalModIntegers}
    (hf : HasInvariant inv f q) (hg : HasInvariant inv g q') :
    HasInvariant inv (fun σ τ => f σ τ * g σ τ) (q + q') := by
  obtain ⟨c, hc, rfl⟩ := hf
  obtain ⟨d, hd, rfl⟩ := hg
  refine ⟨c + d, ?_, by rw [map_add, hadd]⟩
  rw [unitsCocycleFunction_add, hc, hd]
  rfl

theorem HasInvariant.inv_of_add [IsSepClosure F K] (hinv : IsLocalInvariant F K inv)
    (hadd : ∀ x y, inv (x + y) = inv x + inv y)
    {f : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} {q : RationalModIntegers}
    (hf : HasInvariant inv f q) : HasInvariant inv (fun σ τ => (f σ τ)⁻¹) (-q) := by
  obtain ⟨c, hc, rfl⟩ := hf
  refine ⟨-c, ?_, ?_⟩
  · rw [unitsCocycleFunction_neg, hc]
    rfl
  · have h0 := hadd (cohomologyπ (unitsModule F K) 2 c) (cohomologyπ (unitsModule F K) 2 (-c))
    rw [← map_add, add_neg_cancel, map_zero, (hinv.eq_zero_iff 0).2 rfl] at h0
    rw [eq_neg_iff_add_eq_zero]
    exact (add_comm _ _).trans h0.symm

/-- A locally constant `2`-cocycle `Γ × Γ → Kˣ` has an invariant. -/
theorem exists_hasInvariant {f : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ}
    (hf : IsLocallyConstant fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => f p.1 p.2)
    (hcoc : ∀ σ τ ρ, σ • f τ ρ * f σ (τ * ρ) = f σ τ * f (σ * τ) ρ) :
    ∃ q, HasInvariant inv f q := by
  let φ : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) → unitsModule F K := fun p => Additive.ofMul (f p.1 p.2)
  have hmem : φ ∈ groupCohomology.cocycles₂ (unitsModule F K) := by
    rw [groupCohomology.mem_cocycles₂_iff]
    intro g h j
    rw [unitsModule_ρ_apply]
    change Additive.ofMul (f (g * h) j * f g h) =
      Additive.ofMul (galUnitsHom F K g (f h j) * f g (h * j))
    rw [show f (g * h) j * f g h = f g h * f (g * h) j from mul_comm _ _, ← hcoc g h j]
    rfl
  have hlc : IsLocallyConstant fun v : Fin 2 → (K ≃ₐ[F] K) =>
      (⟨φ, hmem⟩ : groupCohomology.cocycles₂ (unitsModule F K)) (v 0, v 1) :=
    (hf.comp_continuous (f := fun v : Fin 2 → (K ≃ₐ[F] K) => (v 0, v 1))
      ((continuous_apply 0).prodMk (continuous_apply 1))).comp (Additive.ofMul (α := Kˣ))
  exact ⟨_, cocyclesOfCocycles₂ _ ⟨φ, hmem⟩ hlc,
    cochainOf_cocycleι_cocyclesOfCocycles₂ _ _ _, rfl⟩

end Invariant

section Quotient

variable [IsGalois F K] (i : Level F K)

omit [IsGalois F K] in
theorem exists_out_smul (σ : K ≃ₐ[F] K) (x : i.Quot) :
    ∃ ν ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), (σ • x).out = σ * x.out * ν := by
  obtain ⟨ν, hν⟩ := QuotientGroup.mk_out_eq_mul (i.subgroup : Subgroup (K ≃ₐ[F] K)) (σ * x.out)
  refine ⟨ν, ν.2, ?_⟩
  have hx : σ • x = ((σ * x.out : K ≃ₐ[F] K) : i.Quot) := by
    conv_lhs => rw [← QuotientGroup.out_eq' x]
    rfl
  rw [hx]
  exact hν

omit [IsGalois F K] in
theorem exists_out_mul (x : i.Quot) (σ : K ≃ₐ[F] K) :
    ∃ ν ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), (x * (σ : i.Quot)).out = x.out * σ * ν := by
  obtain ⟨ν, hν⟩ := QuotientGroup.mk_out_eq_mul (i.subgroup : Subgroup (K ≃ₐ[F] K)) (x.out * σ)
  refine ⟨ν, ν.2, ?_⟩
  have hx : x * (σ : i.Quot) = ((x.out * σ : K ≃ₐ[F] K) : i.Quot) := by
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
  rw [hx]
  exact hν

/-- Reindexing a product over `Γ_{E/F}` by right multiplication, for a function on `Γ` that is
invariant under right multiplication by `N`. -/
theorem prod_out_mul_right {M : Type*} [CommMonoid M] {f : (K ≃ₐ[F] K) → M}
    (hf : ∀ g ν, ν ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) → f (g * ν) = f g) (σ : K ≃ₐ[F] K) :
    ∏ x : i.Quot, f (x.out * σ) = ∏ x : i.Quot, f x.out := by
  refine Fintype.prod_equiv (Equiv.mulRight (σ : i.Quot)) _ _ fun x => ?_
  obtain ⟨ν, hν, h⟩ := exists_out_mul i x σ
  rw [Equiv.coe_mulRight, h, hf _ _ hν]

theorem prod_smul_eq {M : Type*} [CommMonoid M] (f : i.Quot → M) (σ : K ≃ₐ[F] K) :
    ∏ x : i.Quot, f (σ • x) = ∏ x : i.Quot, f x :=
  Fintype.prod_equiv (MulAction.toPerm σ) _ _ fun _ => rfl

end Quotient

theorem smul_finset_prod_univ {G M ι : Type*} [Monoid G] [CommMonoid M] [MulDistribMulAction G M]
    [Fintype ι] (g : G) (f : ι → M) : g • ∏ x, f x = ∏ x, g • f x :=
  map_prod (MulDistribMulAction.toMonoidHom M g) f Finset.univ

section Norm

variable {A : Type*} [CommGroup A] [MulDistribMulAction (K ≃ₐ[F] K) A]

variable (F K A) in
/-- The Galois-equivariant characters `χ(σ a) = σ(χ(a))` of `A`, that is the Galois invariants of
`X^*(Z) = Hom(A, Kˣ)` for the action `(σχ)(a) = σ(χ(σ⁻¹ a))`. -/
def equivariantCharacters : Subgroup (A →* Kˣ) where
  carrier := {χ | ∀ (σ : K ≃ₐ[F] K) (a : A), χ (σ • a) = σ • χ a}
  one_mem' σ a := (smul_one σ).symm
  mul_mem' {χ ψ} hχ hψ σ a := by
    change χ (σ • a) * ψ (σ • a) = σ • (χ a * ψ a)
    rw [hχ σ a, hψ σ a, smul_mul']
  inv_mem' {χ} hχ σ a := by
    change (χ (σ • a))⁻¹ = σ • (χ a)⁻¹
    rw [hχ σ a, smul_inv']

theorem mem_equivariantCharacters {χ : A →* Kˣ} :
    χ ∈ equivariantCharacters F K A ↔ ∀ (σ : K ≃ₐ[F] K) (a : A), χ (σ • a) = σ • χ a :=
  Iff.rfl

/-- The twist `a ↦ g⁻¹(χ(g a))` of a character `χ` by `g ∈ Γ`. -/
def twistCharacter (g : K ≃ₐ[F] K) (χ : A →* Kˣ) : A →* Kˣ where
  toFun a := g⁻¹ • χ (g • a)
  map_one' := by rw [smul_one, map_one, smul_one]
  map_mul' a b := by rw [smul_mul', map_mul, smul_mul']

theorem twistCharacter_apply (g : K ≃ₐ[F] K) (χ : A →* Kˣ) (a : A) :
    twistCharacter g χ a = g⁻¹ • χ (g • a) := rfl

theorem apply_smul_eq_smul_twistCharacter (g : K ≃ₐ[F] K) (χ : A →* Kˣ) (a : A) :
    χ (g • a) = g • twistCharacter g χ a := by
  rw [twistCharacter_apply, smul_inv_smul]

variable [IsGalois F K]

/-- The norm `N_{E/F} χ = ∏_{x ∈ Γ_{E/F}} x⁻¹ χ` of a character, with `(x⁻¹χ)(a) = x⁻¹(χ(x a))`
computed on representatives `x.out ∈ Γ`. -/
def levelCharacterNorm (i : Level F K) (χ : A →* Kˣ) : A →* Kˣ :=
  ∏ x : i.Quot, twistCharacter x.out χ

theorem levelCharacterNorm_apply (i : Level F K) (χ : A →* Kˣ) (a : A) :
    levelCharacterNorm i χ a = ∏ x : i.Quot, x.out⁻¹ • χ (x.out • a) := by
  rw [levelCharacterNorm, MonoidHom.finsetProd_apply]
  rfl

omit [IsGalois F K] in
theorem smul_pow_eq_one {y : Kˣ} {n : ℕ} (hy : y ^ n = 1) (σ : K ≃ₐ[F] K) : (σ • y) ^ n = 1 := by
  rw [← smul_pow', hy, smul_one]

theorem apply_pow_eq_one {n : ℕ} (hn : ∀ a : A, a ^ n = 1) (χ : A →* Kˣ) (a : A) :
    χ a ^ n = 1 := by
  rw [← map_pow, hn, map_one]

variable (i : Level F K)

/-- The norm of a character is Galois equivariant when `N` acts trivially on `A` and on `μ_n`. -/
theorem levelCharacterNorm_mem (hn : ∀ a : A, a ^ (i.order : ℕ) = 1)
    (hNA : ∀ ν ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), ∀ a : A, ν • a = a)
    (hNμ : ∀ ν ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), ∀ y : Kˣ, y ^ (i.order : ℕ) = 1 → ν • y = y)
    (χ : A →* Kˣ) : levelCharacterNorm i χ ∈ equivariantCharacters F K A := by
  intro σ a
  rw [levelCharacterNorm_apply, levelCharacterNorm_apply, smul_finset_prod_univ]
  have h := prod_out_mul_right i (f := fun g => σ • (g⁻¹ • χ (g • a))) (fun g ν hν => by
    rw [mul_inv_rev, mul_smul, mul_smul, hNA ν hν,
      hNμ _ (inv_mem hν) _ (smul_pow_eq_one (apply_pow_eq_one hn χ _) _)]) σ
  rw [← h]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [mul_inv_rev, mul_smul, mul_smul, smul_inv_smul]

/-- The `1`-cochain `σ ↦ ∏_x x⁻¹ χ(c(x, σ))` whose coboundary is `N_{E/F} χ ∘ c`. -/
def normCochain (χ : A →* Kˣ) (c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → A) (σ : K ≃ₐ[F] K) : Kˣ :=
  ∏ x : i.Quot, x.out⁻¹ • χ (c x.out σ)

theorem isLocallyConstant_normCochain (χ : A →* Kˣ) {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → A}
    (hc : IsTwoCocycle c) : IsLocallyConstant (normCochain i χ c) :=
  isLocallyConstant_prod_of_forall fun x =>
    (hc.1.comp_continuous (Continuous.prodMk_right x.out)).comp fun a => x.out⁻¹ • χ a

/-- **Norms give coboundaries.** If `c` is a `2`-cocycle that is right `N`-invariant in its first
variable, then `N_{E/F} χ ∘ c` is the coboundary of `normCochain`. -/
theorem levelCharacterNorm_comp_eq (hn : ∀ a : A, a ^ (i.order : ℕ) = 1)
    (hNμ : ∀ ν ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), ∀ y : Kˣ, y ^ (i.order : ℕ) = 1 → ν • y = y)
    {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → A} (hc : IsTwoCocycle c)
    (hNc : ∀ σ τ ν, ν ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) → c (σ * ν) τ = c σ τ)
    (χ : A →* Kˣ) (σ τ : K ≃ₐ[F] K) :
    levelCharacterNorm i χ (c σ τ) = Units.map (σ : K →* K) (normCochain i χ c τ) *
      (normCochain i χ c (σ * τ))⁻¹ * normCochain i χ c σ := by
  have hterm : ∀ g : K ≃ₐ[F] K, g⁻¹ • χ (g • c σ τ) =
      g⁻¹ • χ (c g σ) * g⁻¹ • χ (c (g * σ) τ) * (g⁻¹ • χ (c g (σ * τ)))⁻¹ := by
    intro g
    have h := hc.2 g σ τ
    rw [← eq_mul_inv_iff_mul_eq] at h
    rw [h, map_mul, map_mul, map_inv, smul_mul', smul_mul', smul_inv']
  have hM : ∏ x : i.Quot, x.out⁻¹ • χ (c (x.out * σ) τ) = σ • normCochain i χ c τ := by
    rw [normCochain, smul_finset_prod_univ]
    have h := prod_out_mul_right i (f := fun g => σ • (g⁻¹ • χ (c g τ))) (fun g ν hν => by
      rw [hNc _ _ _ hν, mul_inv_rev, mul_smul,
        hNμ _ (inv_mem hν) _ (smul_pow_eq_one (apply_pow_eq_one hn χ _) _)]) σ
    rw [← h]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [mul_inv_rev, mul_smul, smul_inv_smul]
  rw [levelCharacterNorm_apply, Finset.prod_congr rfl fun x _ => hterm x.out, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_inv_distrib, hM, ← units_smul_eq_map]
  change normCochain i χ c σ * _ * (normCochain i χ c (σ * τ))⁻¹ = _
  rw [mul_comm (normCochain i χ c σ), mul_right_comm]

end Norm

section Beta

variable {A : Type*} [CommGroup A] [Finite A] [IsSepClosed K] [CharZero K]

variable (K) in
theorem hasEnoughRootsOfUnity_of_ne_zero {m : ℕ} (hm : m ≠ 0) : HasEnoughRootsOfUnity K m := by
  have : NeZero (m : K) := ⟨by exact_mod_cast hm⟩
  infer_instance

theorem finite_monoidHom_units : Finite (A →* Kˣ) := by
  have := hasEnoughRootsOfUnity_of_ne_zero K (Monoid.exponent_ne_zero_of_finite (G := A))
  refine Nat.finite_of_card_ne_zero ?_
  rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  exact Nat.card_pos.ne'

/-- Every homomorphism on a subgroup `E` of the characters of `A` is evaluation at some `β ∈ A`
(Pontryagin duality for the finite group `A` with values in `Kˣ`). -/
theorem exists_apply_eq_of_subgroup (E : Subgroup (A →* Kˣ)) (h₀ : E →* Kˣ) :
    ∃ β : A, ∀ χ (hχ : χ ∈ E), χ β = h₀ ⟨χ, hχ⟩ := by
  have := finite_monoidHom_units (A := A) (K := K)
  have : HasEnoughRootsOfUnity K (Monoid.exponent (A →* Kˣ)) :=
    hasEnoughRootsOfUnity_of_ne_zero K (Monoid.exponent_ne_zero_of_finite (G := A →* Kˣ))
  have : HasEnoughRootsOfUnity K (Monoid.exponent A) :=
    hasEnoughRootsOfUnity_of_ne_zero K (Monoid.exponent_ne_zero_of_finite (G := A))
  obtain ⟨h, hh⟩ := MonoidHom.domRestrict_surjective (G := A →* Kˣ) K E h₀
  refine ⟨CommGroup.monoidHomMonoidHomEquiv A K h, fun χ hχ => ?_⟩
  rw [CommGroup.apply_monoidHomMonoidHomEquiv, ← hh]
  rfl

/-- Given an additive `λ : E → ℚ/ℤ` on a subgroup `E` of the characters of `A` (with
`a ^ n = 1` on `A`) vanishing on the image of `N`, there is `β ∈ A` with `χ(β) = ζ^k` and
`k/n ≡ -λ(χ)` for `χ ∈ E`, and `N(χ)(β) = 1` for every `χ`. -/
theorem exists_beta {n : ℕ} (hn0 : 0 < n) (hn : ∀ a : A, a ^ n = 1) {ζ : Kˣ} (hζ : ζ ^ n = 1)
    (E : Subgroup (A →* Kˣ)) (lam : (A →* Kˣ) → RationalModIntegers)
    (hlam : ∀ χ ∈ E, ∀ ψ ∈ E, lam (χ * ψ) = lam χ + lam ψ)
    (N : (A →* Kˣ) → A →* Kˣ) (hNE : ∀ χ, N χ ∈ E) (hN : ∀ χ, lam (N χ) = 0) :
    ∃ β : A, (∀ χ, N χ β = 1) ∧
      ∀ χ ∈ E, ∃ k : ℕ, χ β = ζ ^ k ∧ rationalClass ((k : ℚ) / n) = -lam χ := by
  have h1 : lam 1 = 0 := by
    have h := hlam 1 (one_mem E) 1 (one_mem E)
    rw [show (1 : A →* Kˣ) * 1 = 1 from mul_one (1 : A →* Kˣ)] at h
    simpa using h
  have hpow : ∀ χ ∈ E, ∀ m : ℕ, lam (χ ^ m) = m • lam χ := by
    intro χ hχ m
    induction m with
    | zero => rw [show χ ^ 0 = (1 : A →* Kˣ) from pow_zero χ, zero_smul, h1]
    | succ m ih =>
      rw [show χ ^ (m + 1) = χ ^ m * χ from pow_succ χ m, hlam _ (pow_mem hχ m) _ hχ, ih,
        succ_nsmul]
  have htor : ∀ χ ∈ E, n • (-lam χ) = 0 := by
    intro χ hχ
    have hχn : χ ^ n = 1 := MonoidHom.ext fun a => by
      rw [MonoidHom.pow_apply, ← map_pow, hn, map_one, MonoidHom.one_apply]
    rw [smul_neg, ← hpow χ hχ n, hχn, h1, neg_zero]
  choose! k hk using fun χ (hχ : χ ∈ E) => exists_nat_rationalClass_eq hn0 (htor χ hχ)
  have hk0 : ∀ χ ∈ E, lam χ = 0 → ζ ^ k χ = 1 := by
    intro χ hχ h0
    refine (pow_eq_pow_of_rationalClass_eq hn0 hζ (b := 0) ?_).trans (pow_zero ζ)
    rw [hk χ hχ, h0, neg_zero, Nat.cast_zero, zero_div, map_zero]
  let h₀ : E →* Kˣ :=
    { toFun := fun χ => ζ ^ k χ.1
      map_one' := hk0 1 (one_mem E) h1
      map_mul' := fun χ ψ => by
        change ζ ^ k (χ.1 * ψ.1) = ζ ^ k χ.1 * ζ ^ k ψ.1
        rw [← pow_add]
        refine pow_eq_pow_of_rationalClass_eq hn0 hζ ?_
        rw [hk _ (mul_mem χ.2 ψ.2), hlam _ χ.2 _ ψ.2, Nat.cast_add, add_div, map_add,
          hk _ χ.2, hk _ ψ.2, neg_add] }
  obtain ⟨β, hβ⟩ := exists_apply_eq_of_subgroup E h₀
  refine ⟨β, fun χ => ?_, fun χ hχ => ⟨k χ, hβ χ hχ, hk χ hχ⟩⟩
  rw [hβ _ (hNE χ)]
  exact hk0 _ (hNE χ) (hN χ)

end Beta

section RootPow

variable {A : Type*} [CommGroup A]

open Classical in
/-- `rootPow ζ β y = β ^ k` when `y = ζ ^ k` (and `1` when `y` is not a power of `ζ`). For a
primitive `n`-th root of unity `ζ` and `β ^ n = 1` this is, on `μ_n`, the homomorphism
`μ_n → A` sending `ζ` to `β`. -/
def rootPow (ζ : Kˣ) (β : A) (y : Kˣ) : A :=
  if h : ∃ k : ℕ, ζ ^ k = y then β ^ h.choose else 1

theorem rootPow_eq {n : ℕ} {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ n) {β : A} (hβ : β ^ n = 1)
    {k : ℕ} {y : Kˣ} (hy : ζ ^ k = y) : rootPow ζ β y = β ^ k := by
  have h : ∃ k : ℕ, ζ ^ k = y := ⟨k, hy⟩
  rw [rootPow, dite_eq_left_of_eq_true (eq_true h)]
  have h1 : h.choose ≡ k [MOD n] := by
    rw [hζ.eq_orderOf]
    exact pow_eq_pow_iff_modEq.mp (h.choose_spec.trans hy.symm)
  exact pow_eq_pow_iff_modEq.mpr (h1.of_dvd (orderOf_dvd_of_pow_eq_one hβ))

theorem rootPow_mul {n : ℕ} [NeZero n] {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ n) {β : A}
    (hβ : β ^ n = 1) {y z : Kˣ} (hy : y ^ n = 1) (hz : z ^ n = 1) :
    rootPow ζ β (y * z) = rootPow ζ β y * rootPow ζ β z := by
  obtain ⟨a, rfl⟩ := exists_pow_eq_of_pow_eq_one K hζ hy
  obtain ⟨b, rfl⟩ := exists_pow_eq_of_pow_eq_one K hζ hz
  rw [← pow_add, rootPow_eq hζ hβ (k := a + b) rfl, rootPow_eq hζ hβ (k := a) rfl,
    rootPow_eq hζ hβ (k := b) rfl, pow_add]

/-- If `θ(β) = ζ^t` then `θ(rootPow ζ β y) = y^t` for `y ∈ μ_n`. -/
theorem apply_rootPow {n : ℕ} [NeZero n] {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ n) {β : A}
    (hβ : β ^ n = 1) (θ : A →* Kˣ) {t : ℕ} (ht : θ β = ζ ^ t) {y : Kˣ} (hy : y ^ n = 1) :
    θ (rootPow ζ β y) = y ^ t := by
  obtain ⟨k, rfl⟩ := exists_pow_eq_of_pow_eq_one K hζ hy
  rw [rootPow_eq hζ hβ (k := k) rfl, map_pow, ht, ← pow_mul, ← pow_mul, mul_comm]

end RootPow

section Psi

variable {A : Type*} [CommGroup A] [MulDistribMulAction (K ≃ₐ[F] K) A] [IsGalois F K]
  (i : Level F K)

/-- The homomorphism `R_{E/F}[n] = Maps(Γ_{E/F}, μ_n) → A`, `f ↦ ∏_x x(rootPow ζ β (x⁻¹ f(x)))`,
induced from the homomorphism `μ_n → A`, `ζ ↦ β`, on representatives `x.out ∈ Γ`. -/
def levelPsiR {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ (i.order : ℕ)) {β : A}
    (hβ : β ^ (i.order : ℕ) = 1) : levelR i →* A where
  toFun f := ∏ x : i.Quot, x.out • rootPow ζ β (x.out⁻¹ • f.1 x)
  map_one' := by
    refine Finset.prod_eq_one fun x _ => ?_
    change x.out • rootPow ζ β (x.out⁻¹ • (1 : Kˣ)) = 1
    rw [smul_one, rootPow_eq hζ hβ (k := 0) (pow_zero ζ), pow_zero, smul_one]
  map_mul' f g := by
    have : NeZero (i.order : ℕ) := ⟨i.order.ne_zero⟩
    change ∏ x : i.Quot, x.out • rootPow ζ β (x.out⁻¹ • (f.1 x * g.1 x)) =
      (∏ x : i.Quot, x.out • rootPow ζ β (x.out⁻¹ • f.1 x)) *
        ∏ x : i.Quot, x.out • rootPow ζ β (x.out⁻¹ • g.1 x)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [smul_mul', rootPow_mul hζ hβ (smul_pow_eq_one (f.2 x) _) (smul_pow_eq_one (g.2 x) _),
      smul_mul']

theorem levelPsiR_apply {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ (i.order : ℕ)) {β : A}
    (hβ : β ^ (i.order : ℕ) = 1) (f : levelR i) :
    levelPsiR i hζ hβ f = ∏ x : i.Quot, x.out • rootPow ζ β (x.out⁻¹ • f.1 x) := rfl

/-- An equivariant character `χ` with `χ(β) = ζ^k` pulls back along `levelPsiR` to the character
`f ↦ ∏_x f(x)^k`. -/
theorem apply_levelPsiR {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ (i.order : ℕ)) {β : A}
    (hβ : β ^ (i.order : ℕ) = 1) (χ : A →* Kˣ) (hχ : χ ∈ equivariantCharacters F K A) {k : ℕ}
    (hk : χ β = ζ ^ k) (f : levelR i) : χ (levelPsiR i hζ hβ f) = levelCharacterR i k f := by
  have : NeZero (i.order : ℕ) := ⟨i.order.ne_zero⟩
  rw [levelPsiR_apply, map_prod]
  change _ = ∏ x : i.Quot, f.1 x ^ k
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [mem_equivariantCharacters.mp hχ, apply_rootPow hζ hβ χ hk (smul_pow_eq_one (f.2 x) _),
    smul_pow', smul_inv_smul]

variable [Finite A] [IsSepClosed K] [CharZero K]

/-- `levelPsiR` kills the constant maps when `N_{E/F} χ (β) = 1` for every character `χ`. -/
theorem levelPsiR_eq_one_of_mem {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ (i.order : ℕ)) {β : A}
    (hβ : β ^ (i.order : ℕ) = 1) (hβN : ∀ χ : A →* Kˣ, levelCharacterNorm i χ β = 1) {f : levelR i}
    (hf : f.1 ∈ levelDiagonal i) : levelPsiR i hζ hβ f = 1 := by
  have : NeZero (i.order : ℕ) := ⟨i.order.ne_zero⟩
  have : HasEnoughRootsOfUnity K (Monoid.exponent A) :=
    hasEnoughRootsOfUnity_of_ne_zero K Monoid.exponent_ne_zero_of_finite
  obtain ⟨y, hy, hfy⟩ := hf
  obtain ⟨t, rfl⟩ := exists_pow_eq_of_pow_eq_one K hζ hy
  refine (CommGroup.forall_apply_eq_apply_iff (M := K) A).mp fun χ => ?_
  rw [map_one, levelPsiR_apply, map_prod]
  have hx : ∀ x : i.Quot, χ (x.out • rootPow ζ β (x.out⁻¹ • f.1 x)) =
      twistCharacter x.out χ β ^ t := by
    intro x
    have hθ : twistCharacter x.out χ β ^ (i.order : ℕ) = 1 := by
      rw [← map_pow, hβ, map_one]
    obtain ⟨s, hs⟩ := exists_pow_eq_of_pow_eq_one K hζ hθ
    rw [apply_smul_eq_smul_twistCharacter x.out χ,
      apply_rootPow hζ hβ _ hs.symm (smul_pow_eq_one (f.2 x) _), smul_pow', smul_inv_smul,
      hfy x, ← hs, ← pow_mul, ← pow_mul, mul_comm]
  have hN := hβN χ
  rw [levelCharacterNorm, MonoidHom.finsetProd_apply] at hN
  rw [Finset.prod_congr rfl fun x _ => hx x, Finset.prod_pow, hN, one_pow]

/-- The homomorphism `u_{E/F,n} → A` induced by `levelPsiR`. -/
def levelPsi {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ (i.order : ℕ)) {β : A}
    (hβ : β ^ (i.order : ℕ) = 1) (hβN : ∀ χ : A →* Kˣ, levelCharacterNorm i χ β = 1) : LevelU i →* A :=
  QuotientGroup.lift _ (levelPsiR i hζ hβ) (by
    intro f hf
    rw [MonoidHom.mem_ker]
    exact levelPsiR_eq_one_of_mem i hζ hβ hβN (Subgroup.mem_subgroupOf.mp hf))

/-- `levelPsi` is Galois equivariant when `N` acts trivially on `A` and on `μ_n`. -/
theorem levelPsi_smul {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ (i.order : ℕ)) {β : A}
    (hβ : β ^ (i.order : ℕ) = 1) (hβN : ∀ χ : A →* Kˣ, levelCharacterNorm i χ β = 1)
    (hNA : ∀ ν ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), ∀ a : A, ν • a = a)
    (hNμ : ∀ ν ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), ∀ y : Kˣ, y ^ (i.order : ℕ) = 1 → ν • y = y)
    (σ : K ≃ₐ[F] K) (y : LevelU i) :
    levelPsi i hζ hβ hβN (σ • y) = σ • levelPsi i hζ hβ hβN y := by
  induction y using QuotientGroup.induction_on with
  | H f =>
    change levelPsiR i hζ hβ (levelRAction i σ f) = σ • levelPsiR i hζ hβ f
    rw [levelPsiR_apply, levelPsiR_apply, smul_finset_prod_univ]
    refine (prod_smul_eq i _ σ).symm.trans (Finset.prod_congr rfl fun x _ => ?_)
    obtain ⟨ν, hν, h⟩ := exists_out_smul i σ x
    have h1 : (σ • x).out⁻¹ • (levelRAction i σ f).1 (σ • x) = x.out⁻¹ • f.1 x := by
      change (σ • x).out⁻¹ • Units.map (σ : K →* K) (f.1 (σ⁻¹ • σ • x)) = _
      rw [inv_smul_smul, ← units_smul_eq_map, h, mul_inv_rev, mul_inv_rev, mul_smul, mul_smul,
        inv_smul_smul]
      exact hNμ _ (inv_mem hν) _ (smul_pow_eq_one (f.2 x) _)
    have h2 : ∀ a : A, (σ • x).out • a = σ • x.out • a := by
      intro a
      rw [h, mul_smul, mul_smul, hNA ν hν]
    rw [h1, h2]

/-- An equivariant character `χ` with `χ(β) = ζ^k` pulls back along `levelPsi` to the character
`k · N_{E/F}` of `u_{E/F,n}`. -/
theorem exists_comp_levelPsi_eq {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ (i.order : ℕ)) {β : A}
    (hβ : β ^ (i.order : ℕ) = 1) (hβN : ∀ χ : A →* Kˣ, levelCharacterNorm i χ β = 1) (χ : A →* Kˣ)
    (hχ : χ ∈ equivariantCharacters F K A) {k : ℕ} (hk : χ β = ζ ^ k) :
    ∃ ha : (i.order : ℕ) ∣ k * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index,
      χ.comp (levelPsi i hζ hβ hβN) = levelCharacter i k ha := by
  have hζ1 : ζ ^ (k * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index) = 1 := by
    let f₀ : levelR i := ⟨fun _ => ζ, fun _ => hζ.pow_eq_one⟩
    have h0 := apply_levelPsiR i hζ hβ χ hχ hk f₀
    rw [levelPsiR_eq_one_of_mem i hζ hβ hβN (f := f₀) ⟨ζ, hζ.pow_eq_one, fun _ => rfl⟩,
      map_one] at h0
    change 1 = ∏ x : i.Quot, ζ ^ k at h0
    rw [Finset.prod_const, Finset.card_univ, ← pow_mul, ← Nat.card_eq_fintype_card] at h0
    exact h0.symm
  refine ⟨(hζ.pow_eq_one_iff_dvd _).mp hζ1, MonoidHom.ext fun y => ?_⟩
  induction y using QuotientGroup.induction_on with
  | H f => exact apply_levelPsiR i hζ hβ χ hχ hk f

end Psi

section Level

variable [IsGalois F K]

theorem isLocallyConstant_smul_units (y : Kˣ) :
    IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • y := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
  have ho := (stabilizer_isOpen_of_isIntegral (K := F) (y : K)).preimage
    (show Continuous (fun τ : K ≃ₐ[F] K => σ⁻¹ * τ) from continuous_const.mul continuous_id)
  have hs : σ ∈ (fun τ : K ≃ₐ[F] K => σ⁻¹ * τ) ⁻¹'
      (MulAction.stabilizer (K ≃ₐ[F] K) (y : K) : Set (K ≃ₐ[F] K)) := by simp
  filter_upwards [ho.mem_nhds hs] with τ ht
  exact Units.ext (σ.symm_apply_eq.mp ht)

/-- A level `(N, n)` such that `N` acts trivially on `A` and on `ζ`, and `c` is invariant under
right multiplication by `N` in its first variable. -/
theorem exists_level {A : Type*} [CommGroup A] [Finite A] [MulDistribMulAction (K ≃ₐ[F] K) A]
    (hA : ∀ a : A, IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • a)
    {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → A}
    (hc : IsLocallyConstant fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => c p.1 p.2) (ζ : Kˣ) (n : ℕ+) :
    ∃ i : Level F K, i.order = n ∧
      (∀ ν ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), ∀ a : A, ν • a = a) ∧
      (∀ ν ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), ν • ζ = ζ) ∧
      ∀ σ τ ν, ν ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) → c (σ * ν) τ = c σ τ := by
  let f : (Fin 2 → K ≃ₐ[F] K) → A × (A → A) × Kˣ :=
    fun x => (c (x 0) (x 1), fun a => x 0 • a, x 0 • ζ)
  have hf : IsLocallyConstant f := by
    refine IsLocallyConstant.prodMk ?_ (IsLocallyConstant.prodMk ?_ ?_)
    · exact hc.comp_continuous (f := fun x : Fin 2 → K ≃ₐ[F] K => (x 0, x 1))
        ((continuous_apply 0).prodMk (continuous_apply 1))
    · exact (isLocallyConstant_pi_of_forall (f := fun (σ : K ≃ₐ[F] K) (a : A) => σ • a)
        hA).comp_continuous (f := fun x : Fin 2 → K ≃ₐ[F] K => x 0) (continuous_apply 0)
    · exact (isLocallyConstant_smul_units ζ).comp_continuous
        (f := fun x : Fin 2 → K ≃ₐ[F] K => x 0) (continuous_apply 0)
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_pi_of_isLocallyConstant hf
  have key : ∀ σ τ ν, ν ∈ U → f ![σ, τ] = f ![σ * ν, τ] := fun σ τ ν hν =>
    hU _ _ fun j => by
      fin_cases j
      · simpa using hν
      · simp
  refine ⟨⟨U, n⟩, rfl, fun ν hν a => ?_, fun ν hν => ?_, fun σ τ ν hν => ?_⟩
  · have := congrArg (fun p => p.2.1 a) (key 1 1 ν hν)
    simpa [f] using this.symm
  · have := congrArg (fun p => p.2.2) (key 1 1 ν hν)
    simpa [f] using this.symm
  · have := congrArg Prod.fst (key σ τ ν hν)
    simpa [f] using this.symm

end Level

/-- The cocycle `ξ_s` of a continuous section, pushed along an algebraic Galois-equivariant
`φ : u → A`, is a locally constant `2`-cocycle. -/
theorem UExtension.isTwoCocycle_comp [IsGalois F K] (W : UExtension F K)
    {s : (K ≃ₐ[F] K) → W.carrier} {ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K}
    (hs : Continuous s) (hps : ∀ σ, W.proj (s σ) = σ)
    (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹)
    {A : Type*} [CommGroup A] [MulDistribMulAction (K ≃ₐ[F] K) A] {φ : U F K →* A}
    (hφ : IsAlgebraicHom φ) (heq : ∀ (σ : K ≃ₐ[F] K) (x : U F K), φ (σ • x) = σ • φ x) :
    IsTwoCocycle fun σ τ => φ (ξ σ τ) := by
  have hcont : Continuous fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => ξ p.1 p.2 := by
    apply (W.continuous_incl.isClosedEmbedding W.injective_incl).isEmbedding.continuous_iff.mpr
    have : W.incl ∘ (fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => ξ p.1 p.2) =
        fun p => s p.1 * s p.2 * (s (p.1 * p.2))⁻¹ := funext fun p => hξ p.1 p.2
    rw [this]
    exact ((hs.comp continuous_fst).mul (hs.comp continuous_snd)).mul
      (hs.comp (continuous_fst.mul continuous_snd)).inv
  refine ⟨hφ.isLocallyConstant_comp hcont, fun σ τ ρ => ?_⟩
  have hu : σ • ξ τ ρ * ξ σ (τ * ρ) = ξ σ τ * ξ (σ * τ) ρ := by
    apply W.injective_incl
    have hconj : W.incl (σ • ξ τ ρ) = s σ * W.incl (ξ τ ρ) * (s σ)⁻¹ := by
      rw [W.conj_incl, hps]
    rw [map_mul, map_mul, hconj]
    simp only [hξ]
    rw [mul_assoc σ τ ρ]
    group
  rw [← heq, ← map_mul φ (σ • ξ τ ρ), hu, map_mul]

/-- **Kaletha, Proposition 3.2, surjectivity**, assuming that a `2`-cocycle with values in `A`
is a coboundary once all its pairings with the Galois-equivariant characters of `A` have
invariant `0`. -/
theorem classMap_surjective [IsSepClosure F K]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv)
    (W : UExtension F K) (hW : W.IsCanonical inv)
    {s : (K ≃ₐ[F] K) → W.carrier} {ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K}
    (hs : Continuous s) (hps : ∀ σ, W.proj (s σ) = σ)
    (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹)
    {A : Type*} [CommGroup A] [Finite A] [MulDistribMulAction (K ≃ₐ[F] K) A]
    (hA : ∀ a : A, IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • a)
    (hD1 : ∀ d : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → A, IsTwoCocycle d →
      (∀ χ : A →* Kˣ, (∀ (σ : K ≃ₐ[F] K) (a : A), χ (σ • a) = Units.map (σ : K →* K) (χ a)) →
        HasInvariant inv (fun σ τ => χ (d σ τ)) 0) → IsTwoCoboundary d)
    (c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → A) (hc : IsTwoCocycle c) :
    ∃ φ : U F K →* A, IsAlgebraicHom φ ∧
      (∀ (σ : K ≃ₐ[F] K) (x : U F K), φ (σ • x) = σ • φ x) ∧
      IsTwoCoboundary (fun σ τ => c σ τ * (φ (ξ σ τ))⁻¹) := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : CharZero K := hinv.charZero_sepClosure
  have hadd : ∀ x y, inv (x + y) = inv x + inv y := hinv.map_add
  obtain ⟨s₀, ξ₀, hs₀, hps₀, hξ₀, hW₀⟩ := hW
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_units K (Nat.card A) Nat.card_pos.ne'
  obtain ⟨i, hi, hNA, hNζ, hNc⟩ := exists_level hA hc.1 ζ ⟨Nat.card A, Nat.card_pos⟩
  have hord : (i.order : ℕ) = Nat.card A := by rw [hi]; rfl
  have : NeZero (i.order : ℕ) := ⟨i.order.ne_zero⟩
  have hζ' : IsPrimitiveRoot ζ (i.order : ℕ) := by rw [hord]; exact hζ
  have hn' : ∀ a : A, a ^ (i.order : ℕ) = 1 := fun a => by rw [hord]; exact pow_card_eq_one'
  have hNμ : ∀ ν ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)), ∀ y : Kˣ, y ^ (i.order : ℕ) = 1 →
      ν • y = y := by
    intro ν hν y hy
    obtain ⟨t, rfl⟩ := exists_pow_eq_of_pow_eq_one K hζ' hy
    rw [smul_pow', hNζ ν hν]
  choose! lam hlamE using fun χ (hχ : χ ∈ equivariantCharacters F K A) =>
    exists_hasInvariant (inv := inv) (f := fun σ τ => χ (c σ τ)) (hc.1.comp χ) fun σ τ ρ => by
      show σ • χ (c τ ρ) * χ (c σ (τ * ρ)) = χ (c σ τ) * χ (c (σ * τ) ρ)
      rw [← (mem_equivariantCharacters.mp hχ) σ, ← map_mul χ, ← map_mul χ, hc.2 σ τ ρ]
  have hlam : ∀ χ ∈ equivariantCharacters F K A, ∀ ψ ∈ equivariantCharacters F K A,
      lam (χ * ψ) = lam χ + lam ψ := fun χ hχ ψ hψ =>
    (hlamE _ (mul_mem hχ hψ)).unique ((hlamE χ hχ).mul_of_add hadd (hlamE ψ hψ))
  have hnorm : ∀ χ, lam (levelCharacterNorm i χ) = 0 := fun χ =>
    hasInvariant_eq_zero_of_coboundary hinv (isLocallyConstant_normCochain i χ hc)
      (levelCharacterNorm_comp_eq i hn' hNμ hc hNc χ) (hlamE _ (levelCharacterNorm_mem i hn' hNA hNμ χ))
  obtain ⟨β, hβN, hβE⟩ := exists_beta i.order.pos hn' hζ'.pow_eq_one
    (equivariantCharacters F K A) lam hlam (levelCharacterNorm i) (levelCharacterNorm_mem i hn' hNA hNμ) hnorm
  have hβ : β ^ (i.order : ℕ) = 1 := hn' β
  let φ : U F K →* A := (levelPsi i hζ' hβ hβN).comp (levelProj i)
  have hφ : IsAlgebraicHom φ := ⟨i, _, rfl⟩
  have heq : ∀ (σ : K ≃ₐ[F] K) (x : U F K), φ (σ • x) = σ • φ x := fun σ x =>
    levelPsi_smul i hζ' hβ hβN hNA hNμ σ (levelProj i x)
  refine ⟨φ, hφ, heq, ?_⟩
  rw [W.isTwoCoboundary_div_comp_iff hs hs₀ hps hps₀ hξ hξ₀ hφ heq c]
  refine hD1 _ (hc.mul (W.isTwoCocycle_comp hs₀ hps₀ hξ₀ hφ heq).inv) fun χ hχ => ?_
  have hχE : χ ∈ equivariantCharacters F K A := hχ
  obtain ⟨k, hk1, hk2⟩ := hβE χ hχE
  obtain ⟨ha, hcomp⟩ := exists_comp_levelPsi_eq i hζ' hβ hβN χ hχE hk1
  have h1 : HasInvariant inv (fun σ τ => χ (φ (ξ₀ σ τ))) (lam χ) := by
    have h := hW₀ i k ha
    rw [hk2, neg_neg, ← hcomp] at h
    exact h
  have h2 := (hlamE χ hχE).mul_of_add hadd (h1.inv_of_add hinv hadd)
  rw [add_neg_cancel] at h2
  have hfun : (fun σ τ => χ (c σ τ * (φ (ξ₀ σ τ))⁻¹)) =
      fun σ τ => χ (c σ τ) * (χ (φ (ξ₀ σ τ)))⁻¹ := by
    funext σ τ
    rw [map_mul, map_inv]
  rw [hfun]
  exact h2

end Langlands.Endoscopy.Rigid
