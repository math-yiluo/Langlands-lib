import Langlands.Representation.RankinSelberg.ConjugateRationalFunctions
import Langlands.Representation.RankinSelberg.PadicPairFactors
import Langlands.Representation.Unitary.ConjugateSpace

/-!
# Complex conjugation of JPSS zeta integrals and L-polynomials

For Whittaker functions, Schwartz–Bruhat functions and spectral parameters with conjugate
values, the JPSS integrals are conjugate: `I(W̄, W̄', Φ̄)(s) = conj I(W, W', Φ)(s̄)`. The
Whittaker functionals of the conjugate representation `π̄ = ConjSpace.rep π` for `ψ⁻¹ = ψ.scale
(-1)` are the conjugates of those of `π` for `ψ`, so the zeta values of `(π̄, σ̄)` for `ψ⁻¹` are
the coefficient conjugates of those of `(π, σ)` for `ψ`, and so are the L-polynomials.
-/

noncomputable section

namespace Langlands.RankinSelberg

open Langlands.GeneralLinear Langlands.Whittaker Langlands.HarmonicAnalysis
open MeasureTheory Polynomial
open scoped ComplexConjugate

universe uF uV uW

/-! ### Integrals with conjugate data -/

section Integrals

variable {F : Type uF} [Field F] [TopologicalSpace F]

omit [TopologicalSpace F] in
theorem conj_determinantWeight (abv : AbsoluteValue F ℝ) {n : ℕ}
    (g : Langlands.GeneralLinear n F) (s : ℂ) :
    conj (determinantWeight abv g s) = determinantWeight abv g (conj s) :=
  conj_ofReal_cpow (abv.nonneg _) s

theorem integrable_conj_iff {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ} :
    Integrable (fun x => conj (f x)) μ ↔ Integrable f μ :=
  Complex.conjCLE.integrable_comp_iff

variable {ψ ψ' : UnitaryAdditiveCharacter F} (abv : AbsoluteValue F ℝ) {n : ℕ}

section EqualRank

variable {W : WhittakerFunctions ψ n} {W' : InverseWhittakerFunctions ψ n}
  {Φ : SchwartzBruhat (Fin (n + 1) → F)}
  {W₁ : WhittakerFunctions ψ' n} {W₁' : InverseWhittakerFunctions ψ' n}
  {Φ₁ : SchwartzBruhat (Fin (n + 1) → F)}

theorem equalRankIntegrand_conj (hW : ∀ g, W₁.val g = conj (W.val g))
    (hW' : ∀ g, W₁'.val g = conj (W'.val g)) (hΦ : ∀ x, Φ₁ x = conj (Φ x)) (s : ℂ)
    (q : LeftUnipotentQuotient n F) :
    equalRankIntegrand ψ' abv W₁ W₁' Φ₁ s q =
      conj (equalRankIntegrand ψ abv W W' Φ (conj s) q) := by
  induction q using Quotient.inductionOn with
  | h g =>
    rw [equalRankIntegrand_mk, equalRankIntegrand_mk, hW, hW', hΦ, map_mul, map_mul, map_mul,
      conj_determinantWeight, Complex.conj_conj]

variable [MeasurableSpace (LeftUnipotentQuotient n F)] (μ : Measure (LeftUnipotentQuotient n F))

/-- `I(W₁, W₁', Φ₁)(s) = conj I(W, W', Φ)(s̄)` when `W₁, W₁', Φ₁` are the conjugates. -/
theorem equalRankIntegral_conj (hW : ∀ g, W₁.val g = conj (W.val g))
    (hW' : ∀ g, W₁'.val g = conj (W'.val g)) (hΦ : ∀ x, Φ₁ x = conj (Φ x)) (s : ℂ) :
    equalRankIntegral ψ' abv μ W₁ W₁' Φ₁ s =
      conj (equalRankIntegral ψ abv μ W W' Φ (conj s)) := by
  unfold equalRankIntegral
  rw [← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun q => equalRankIntegrand_conj abv hW hW' hΦ s q)

theorem equalRankConverges_conj_iff (hW : ∀ g, W₁.val g = conj (W.val g))
    (hW' : ∀ g, W₁'.val g = conj (W'.val g)) (hΦ : ∀ x, Φ₁ x = conj (Φ x)) (s : ℂ) :
    EqualRankConverges ψ' abv μ W₁ W₁' Φ₁ s ↔ EqualRankConverges ψ abv μ W W' Φ (conj s) := by
  unfold EqualRankConverges
  rw [show equalRankIntegrand ψ' abv W₁ W₁' Φ₁ s =
      fun q => conj (equalRankIntegrand ψ abv W W' Φ (conj s) q) from
    funext (equalRankIntegrand_conj abv hW hW' hΦ s), integrable_conj_iff]

end EqualRank

section UnequalRank

variable (j k : ℕ) {W : WhittakerFunctions ψ (n + (j + k + 1))}
  {W' : InverseWhittakerFunctions ψ n}
  {W₁ : WhittakerFunctions ψ' (n + (j + k + 1))} {W₁' : InverseWhittakerFunctions ψ' n}

theorem unequalRankIntegrand_conj (hW : ∀ g, W₁.val g = conj (W.val g))
    (hW' : ∀ g, W₁'.val g = conj (W'.val g)) (s : ℂ)
    (x : Matrix (Fin j) (Fin (n + 1)) F) (q : LeftUnipotentQuotient n F) :
    unequalRankIntegrand ψ' abv j k W₁ W₁' s x q =
      conj (unequalRankIntegrand ψ abv j k W W' (conj s) x q) := by
  induction q using Quotient.inductionOn with
  | h g =>
    rw [unequalRankIntegrand_mk, unequalRankIntegrand_mk, hW, hW', map_mul, map_mul,
      conj_determinantWeight]
    congr 2
    simp [map_sub, map_div₀, map_ofNat]

variable [MeasurableSpace (LeftUnipotentQuotient n F)]
  [MeasurableSpace (Matrix (Fin j) (Fin (n + 1)) F)]
  (μ : Measure (LeftUnipotentQuotient n F)) (ν : Measure (Matrix (Fin j) (Fin (n + 1)) F))

theorem unequalRankIntegral_conj (hW : ∀ g, W₁.val g = conj (W.val g))
    (hW' : ∀ g, W₁'.val g = conj (W'.val g)) (s : ℂ) :
    unequalRankIntegral ψ' abv j k μ ν W₁ W₁' s =
      conj (unequalRankIntegral ψ abv j k μ ν W W' (conj s)) := by
  unfold unequalRankIntegral
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only
  rw [← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun x => unequalRankIntegrand_conj abv j k hW hW' s x q)

theorem unequalRankConverges_conj_iff (hW : ∀ g, W₁.val g = conj (W.val g))
    (hW' : ∀ g, W₁'.val g = conj (W'.val g)) (s : ℂ) :
    UnequalRankConverges ψ' abv j k μ ν W₁ W₁' s ↔
      UnequalRankConverges ψ abv j k μ ν W W' (conj s) := by
  unfold UnequalRankConverges
  rw [show (fun qx : LeftUnipotentQuotient n F × Matrix (Fin j) (Fin (n + 1)) F =>
      unequalRankIntegrand ψ' abv j k W₁ W₁' s qx.2 qx.1) =
      fun qx => conj (unequalRankIntegrand ψ abv j k W W' (conj s) qx.2 qx.1) from
    funext fun qx => unequalRankIntegrand_conj abv j k hW hW' s qx.2 qx.1, integrable_conj_iff]

end UnequalRank

end Integrals

/-! ### Continuations of conjugate functions -/

theorem hasRationalContinuation_of_conj {q : ℕ} {f f₁ : ℂ → ℂ}
    (hf : ∀ s, f₁ s = conj (f (conj s))) {R : RationalFunctions}
    (h : HasRationalContinuation q f R) : HasRationalContinuation q f₁ (conjRatFunc R) := by
  rw [show f₁ = fun s => conj (f (conj s)) from funext hf]
  exact h.conj

theorem hasRationalContinuation_conj_iff {q : ℕ} {f f₁ : ℂ → ℂ}
    (hf : ∀ s, f₁ s = conj (f (conj s))) {R : RationalFunctions} :
    HasRationalContinuation q f₁ R ↔ HasRationalContinuation q f (conjRatFunc R) := by
  constructor
  · intro h
    exact hasRationalContinuation_of_conj
      (fun s => by rw [hf, Complex.conj_conj, Complex.conj_conj]) h
  · intro h
    simpa only [conjRatFunc_conjRatFunc] using hasRationalContinuation_of_conj hf h

/-! ### Conjugate Schwartz–Bruhat functions -/

/-- The pointwise conjugate of a Schwartz–Bruhat function. -/
def conjSchwartzBruhat {X : Type*} [TopologicalSpace X] (Φ : SchwartzBruhat X) :
    SchwartzBruhat X :=
  ⟨fun x => conj (Φ x), Φ.locallyConstant.comp _,
    Φ.hasCompactSupport.comp_left (map_zero _)⟩

@[simp] theorem conjSchwartzBruhat_apply {X : Type*} [TopologicalSpace X]
    (Φ : SchwartzBruhat X) (x : X) : conjSchwartzBruhat Φ x = conj (Φ x) :=
  rfl

/-! ### Conjugate functionals -/

section Functionals

variable {G : Type*} [Group G] {N : Subgroup G} {θ θ' : N →* ℂˣ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- The conjugate `v ↦ conj ℓ(v)` of a `θ`-equivariant functional on `V`, as a
`θ̄`-equivariant functional on `ConjSpace V`. -/
def conjFunctional (hθ : ∀ u, (θ' u : ℂ) = conj (θ u : ℂ)) {ρ : Representation ℂ G V}
    (ℓ : functionals N θ ρ) : functionals N θ' (ConjSpace.rep ρ) :=
  ⟨{ toFun := fun v => conj (ℓ.val ((ConjSpace.equiv V).symm v))
     map_add' := fun v w => by simp only [map_add]
     map_smul' := fun c v => by
       rw [ConjSpace.smul_def, LinearEquiv.symm_apply_apply, map_smul, smul_eq_mul, map_mul,
         Complex.conj_conj, RingHom.id_apply, smul_eq_mul] },
   fun u v => by
     change conj (ℓ.val ((ConjSpace.equiv V).symm (ConjSpace.rep ρ (u : G) v))) =
       (θ' u : ℂ) * conj (ℓ.val ((ConjSpace.equiv V).symm v))
     rw [ConjSpace.rep_apply, LinearEquiv.symm_apply_apply, ℓ.property u, map_mul, hθ]⟩

theorem conjFunctional_apply (hθ : ∀ u, (θ' u : ℂ) = conj (θ u : ℂ))
    {ρ : Representation ℂ G V} (ℓ : functionals N θ ρ) (v : ConjSpace V) :
    (conjFunctional hθ ℓ).val v = conj (ℓ.val ((ConjSpace.equiv V).symm v)) :=
  rfl

/-- Every equivariant functional on the conjugate is a conjugate functional. -/
theorem exists_conjFunctional_eq (hθ : ∀ u, (θ' u : ℂ) = conj (θ u : ℂ))
    {ρ : Representation ℂ G V} (ℓ₁ : functionals N θ' (ConjSpace.rep ρ)) :
    ∃ ℓ : functionals N θ ρ, conjFunctional hθ ℓ = ℓ₁ := by
  refine ⟨⟨{ toFun := fun v => conj (ℓ₁.val (ConjSpace.equiv V v))
             map_add' := fun v w => by simp only [map_add]
             map_smul' := fun c v => by
               rw [map_smulₛₗ, map_smul, smul_eq_mul, map_mul, Complex.conj_conj,
                 RingHom.id_apply, smul_eq_mul] }, fun u v => ?_⟩, ?_⟩
  · change conj (ℓ₁.val (ConjSpace.equiv V (ρ (u : G) v))) =
      (θ u : ℂ) * conj (ℓ₁.val (ConjSpace.equiv V v))
    have h := ℓ₁.property u (ConjSpace.equiv V v)
    change ℓ₁.val (ConjSpace.equiv V (ρ (u : G) v)) =
      (θ' u : ℂ) * ℓ₁.val (ConjSpace.equiv V v) at h
    rw [h, map_mul, hθ, Complex.conj_conj]
  · apply Subtype.ext
    apply LinearMap.ext
    intro v
    change conj (conj (ℓ₁.val (ConjSpace.equiv V ((ConjSpace.equiv V).symm v)))) = ℓ₁.val v
    rw [Complex.conj_conj, LinearEquiv.apply_symm_apply]

theorem conjFunctional_val_ne_zero_iff (hθ : ∀ u, (θ' u : ℂ) = conj (θ u : ℂ))
    {ρ : Representation ℂ G V} (ℓ : functionals N θ ρ) :
    (conjFunctional hθ ℓ).val ≠ 0 ↔ ℓ.val ≠ 0 := by
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · ext v
    have := LinearMap.congr_fun h (ConjSpace.equiv V v)
    change conj (ℓ.val ((ConjSpace.equiv V).symm (ConjSpace.equiv V v))) = 0 at this
    simpa using this
  · ext v
    change conj (ℓ.val ((ConjSpace.equiv V).symm v)) = 0
    rw [h]
    simp

/-- The coefficient of `v` for the conjugate functional is the conjugate coefficient. -/
theorem coefficientMap_conjFunctional (hθ : ∀ u, (θ' u : ℂ) = conj (θ u : ℂ))
    {ρ : Representation ℂ G V} (ℓ : functionals N θ ρ) (v : V) (g : G) :
    (coefficientMap (ConjSpace.rep ρ) (conjFunctional hθ ℓ) (ConjSpace.equiv V v)).val g =
      conj ((coefficientMap ρ ℓ v).val g) :=
  rfl

theorem exists_conj_mem_coefficientModel (hθ : ∀ u, (θ' u : ℂ) = conj (θ u : ℂ))
    {ρ : Representation ℂ G V} (ℓ : functionals N θ ρ)
    {f : (equivariantFunctions N θ).toSubmodule} (hf : f ∈ (coefficientModel ρ ℓ).toSubmodule) :
    ∃ f₁ ∈ (coefficientModel (ConjSpace.rep ρ) (conjFunctional hθ ℓ)).toSubmodule,
      ∀ g, f₁.val g = conj (f.val g) := by
  obtain ⟨v, rfl⟩ := hf
  exact ⟨_, ⟨ConjSpace.equiv V v, rfl⟩, fun g => rfl⟩

theorem exists_mem_coefficientModel_of_conj (hθ : ∀ u, (θ' u : ℂ) = conj (θ u : ℂ))
    {ρ : Representation ℂ G V} (ℓ : functionals N θ ρ)
    {f₁ : (equivariantFunctions N θ').toSubmodule}
    (hf₁ : f₁ ∈ (coefficientModel (ConjSpace.rep ρ) (conjFunctional hθ ℓ)).toSubmodule) :
    ∃ f ∈ (coefficientModel ρ ℓ).toSubmodule, ∀ g, f₁.val g = conj (f.val g) := by
  obtain ⟨v, rfl⟩ := hf₁
  exact ⟨_, ⟨(ConjSpace.equiv V).symm v, rfl⟩, fun g => rfl⟩

end Functionals

/-! ### Standard characters of `ψ⁻¹` -/

section Characters

variable {F : Type uF} [Field F] [TopologicalSpace F]

theorem UnitaryAdditiveCharacter.inv_complex_eq_conj (ψ : UnitaryAdditiveCharacter F)
    (x : F) : (ψ.complex x)⁻¹ = conj (ψ.complex x) := by
  rw [ψ.complex_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj]

variable [IsTopologicalRing F]

theorem standardCharacter_scale_neg_one_apply (ψ : UnitaryAdditiveCharacter F) (n : ℕ)
    (u : upperUnipotent (n + 1) F) :
    ((standardCharacter (ψ.scale (-1)) n u : ℂˣ) : ℂ) =
      conj ((standardCharacter ψ n u : ℂˣ) : ℂ) := by
  rw [standardCharacter_scale_neg_one, inverseStandardCharacter_apply, standardCharacter_apply,
    UnitaryAdditiveCharacter.inv_complex_eq_conj]

theorem inverseStandardCharacter_scale_neg_one_apply (ψ : UnitaryAdditiveCharacter F) (n : ℕ)
    (u : upperUnipotent (n + 1) F) :
    ((inverseStandardCharacter (ψ.scale (-1)) n u : ℂˣ) : ℂ) =
      conj ((inverseStandardCharacter ψ n u : ℂˣ) : ℂ) := by
  rw [inverseStandardCharacter_scale_neg_one, inverseStandardCharacter_apply,
    standardCharacter_apply, UnitaryAdditiveCharacter.inv_complex_eq_conj, Complex.conj_conj]

end Characters

/-! ### Whittaker sets of the conjugate representation -/

section WhittakerSets

variable {F : Type uF} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {ψ : UnitaryAdditiveCharacter F} {n : ℕ}
  {π : Representation ℂ (Langlands.GeneralLinear (n + 1) F) V}

theorem exists_conj_mem_whittakerSet {W : WhittakerFunctions ψ n}
    (hW : W ∈ whittakerSet ψ n π) :
    ∃ W₁ ∈ whittakerSet (ψ.scale (-1)) n (ConjSpace.rep π), ∀ g, W₁.val g = conj (W.val g) := by
  obtain ⟨ℓ, hℓ⟩ := hW
  obtain ⟨W₁, hW₁, h⟩ :=
    exists_conj_mem_coefficientModel (standardCharacter_scale_neg_one_apply ψ n) ℓ hℓ
  exact ⟨W₁, ⟨_, hW₁⟩, h⟩

theorem exists_mem_whittakerSet_of_conj {W₁ : WhittakerFunctions (ψ.scale (-1)) n}
    (hW₁ : W₁ ∈ whittakerSet (ψ.scale (-1)) n (ConjSpace.rep π)) :
    ∃ W ∈ whittakerSet ψ n π, ∀ g, W₁.val g = conj (W.val g) := by
  obtain ⟨ℓ₁, hℓ₁⟩ := hW₁
  obtain ⟨ℓ, rfl⟩ := exists_conjFunctional_eq (standardCharacter_scale_neg_one_apply ψ n) ℓ₁
  obtain ⟨W, hW, h⟩ := exists_mem_coefficientModel_of_conj _ ℓ hℓ₁
  exact ⟨W, ⟨ℓ, hW⟩, h⟩

theorem exists_conj_mem_inverseWhittakerSet {W : InverseWhittakerFunctions ψ n}
    (hW : W ∈ inverseWhittakerSet ψ n π) :
    ∃ W₁ ∈ inverseWhittakerSet (ψ.scale (-1)) n (ConjSpace.rep π),
      ∀ g, W₁.val g = conj (W.val g) := by
  obtain ⟨ℓ, hℓ⟩ := hW
  obtain ⟨W₁, hW₁, h⟩ :=
    exists_conj_mem_coefficientModel (inverseStandardCharacter_scale_neg_one_apply ψ n) ℓ hℓ
  exact ⟨W₁, ⟨_, hW₁⟩, h⟩

theorem exists_mem_inverseWhittakerSet_of_conj
    {W₁ : InverseWhittakerFunctions (ψ.scale (-1)) n}
    (hW₁ : W₁ ∈ inverseWhittakerSet (ψ.scale (-1)) n (ConjSpace.rep π)) :
    ∃ W ∈ inverseWhittakerSet ψ n π, ∀ g, W₁.val g = conj (W.val g) := by
  obtain ⟨ℓ₁, hℓ₁⟩ := hW₁
  obtain ⟨ℓ, rfl⟩ :=
    exists_conjFunctional_eq (inverseStandardCharacter_scale_neg_one_apply ψ n) ℓ₁
  obtain ⟨W, hW, h⟩ := exists_mem_coefficientModel_of_conj _ ℓ hℓ₁
  exact ⟨W, ⟨ℓ, hW⟩, h⟩

end WhittakerSets

/-! ### Zeta values -/

section ZetaValues

variable {F : Type uF} [Field F] [TopologicalSpace F] (q : ℕ) {ψ ψ' : UnitaryAdditiveCharacter F}
  (abv : AbsoluteValue F ℝ) {n : ℕ} [MeasurableSpace (LeftUnipotentQuotient n F)]
  (μ : Measure (LeftUnipotentQuotient n F))

/-- Value sets of families in conjugate correspondence are coefficient conjugates. -/
theorem equalRankValuesOf_conj {S : Set (WhittakerFunctions ψ n)}
    {S' : Set (InverseWhittakerFunctions ψ n)} {T : Set (WhittakerFunctions ψ' n)}
    {T' : Set (InverseWhittakerFunctions ψ' n)}
    (hST : ∀ W ∈ S, ∃ W₁ ∈ T, ∀ g, W₁.val g = conj (W.val g))
    (hTS : ∀ W₁ ∈ T, ∃ W ∈ S, ∀ g, W₁.val g = conj (W.val g))
    (hST' : ∀ W ∈ S', ∃ W₁ ∈ T', ∀ g, W₁.val g = conj (W.val g))
    (hTS' : ∀ W₁ ∈ T', ∃ W ∈ S', ∀ g, W₁.val g = conj (W.val g)) :
    equalRankValuesOf q ψ' abv μ T T' = conjRatFunc '' equalRankValuesOf q ψ abv μ S S' := by
  ext R₁
  constructor
  · rintro ⟨W₁, hW₁, W₁', hW₁', Φ₁, ⟨a, ha⟩, hR⟩
    obtain ⟨W, hW, hWv⟩ := hTS W₁ hW₁
    obtain ⟨W', hW', hWv'⟩ := hTS' W₁' hW₁'
    have hΦ : ∀ x, Φ₁ x = conj (conjSchwartzBruhat Φ₁ x) := fun x => by
      rw [conjSchwartzBruhat_apply, Complex.conj_conj]
    refine ⟨conjRatFunc R₁, ⟨W, hW, W', hW', conjSchwartzBruhat Φ₁, ⟨a, fun s hs => ?_⟩, ?_⟩,
      conjRatFunc_conjRatFunc R₁⟩
    · have h := ha (conj s) (by simpa using hs)
      rwa [equalRankConverges_conj_iff abv μ hWv hWv' hΦ, Complex.conj_conj] at h
    · exact (hasRationalContinuation_conj_iff (equalRankIntegral_conj abv μ hWv hWv' hΦ)).1 hR
  · rintro ⟨R, ⟨W, hW, W', hW', Φ, ⟨a, ha⟩, hR⟩, rfl⟩
    obtain ⟨W₁, hW₁, hWv⟩ := hST W hW
    obtain ⟨W₁', hW₁', hWv'⟩ := hST' W' hW'
    have hΦ : ∀ x, conjSchwartzBruhat Φ x = conj (Φ x) := conjSchwartzBruhat_apply Φ
    refine ⟨W₁, hW₁, W₁', hW₁', conjSchwartzBruhat Φ, ⟨a, fun s hs => ?_⟩, ?_⟩
    · rw [equalRankConverges_conj_iff abv μ hWv hWv' hΦ]
      exact ha _ (by simpa using hs)
    · exact hasRationalContinuation_of_conj (equalRankIntegral_conj abv μ hWv hWv' hΦ) hR

theorem unequalRankValuesOf_conj (j k : ℕ) [MeasurableSpace (Matrix (Fin j) (Fin (n + 1)) F)]
    (ν : Measure (Matrix (Fin j) (Fin (n + 1)) F))
    {S : Set (WhittakerFunctions ψ (n + (j + k + 1)))}
    {S' : Set (InverseWhittakerFunctions ψ n)} {T : Set (WhittakerFunctions ψ' (n + (j + k + 1)))}
    {T' : Set (InverseWhittakerFunctions ψ' n)}
    (hST : ∀ W ∈ S, ∃ W₁ ∈ T, ∀ g, W₁.val g = conj (W.val g))
    (hTS : ∀ W₁ ∈ T, ∃ W ∈ S, ∀ g, W₁.val g = conj (W.val g))
    (hST' : ∀ W ∈ S', ∃ W₁ ∈ T', ∀ g, W₁.val g = conj (W.val g))
    (hTS' : ∀ W₁ ∈ T', ∃ W ∈ S', ∀ g, W₁.val g = conj (W.val g)) :
    unequalRankValuesOf q ψ' abv j k μ ν T T' =
      conjRatFunc '' unequalRankValuesOf q ψ abv j k μ ν S S' := by
  ext R₁
  constructor
  · rintro ⟨W₁, hW₁, W₁', hW₁', ⟨a, ha⟩, hR⟩
    obtain ⟨W, hW, hWv⟩ := hTS W₁ hW₁
    obtain ⟨W', hW', hWv'⟩ := hTS' W₁' hW₁'
    refine ⟨conjRatFunc R₁, ⟨W, hW, W', hW', ⟨a, fun s hs => ?_⟩, ?_⟩,
      conjRatFunc_conjRatFunc R₁⟩
    · have h := ha (conj s) (by simpa using hs)
      rwa [unequalRankConverges_conj_iff abv j k μ ν hWv hWv', Complex.conj_conj] at h
    · exact (hasRationalContinuation_conj_iff
        (unequalRankIntegral_conj abv j k μ ν hWv hWv')).1 hR
  · rintro ⟨R, ⟨W, hW, W', hW', ⟨a, ha⟩, hR⟩, rfl⟩
    obtain ⟨W₁, hW₁, hWv⟩ := hST W hW
    obtain ⟨W₁', hW₁', hWv'⟩ := hST' W' hW'
    refine ⟨W₁, hW₁, W₁', hW₁', ⟨a, fun s hs => ?_⟩, ?_⟩
    · rw [unequalRankConverges_conj_iff abv j k μ ν hWv hWv']
      exact ha _ (by simpa using hs)
    · exact hasRationalContinuation_of_conj (unequalRankIntegral_conj abv j k μ ν hWv hWv') hR

variable [IsTopologicalRing F] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W] (ψ)

/-- The equal-rank zeta values of `(π̄, σ̄)` for `ψ⁻¹` are the conjugates of those of
`(π, σ)` for `ψ`. -/
theorem equalRankZetaValues_conj (π : Representation ℂ (Langlands.GeneralLinear (n + 1) F) V)
    (σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F) W) :
    equalRankZetaValues q (ψ.scale (-1)) abv μ (ConjSpace.rep π) (ConjSpace.rep σ) =
      conjRatFunc '' equalRankZetaValues q ψ abv μ π σ :=
  equalRankValuesOf_conj q abv μ (fun _ h => exists_conj_mem_whittakerSet h)
    (fun _ h => exists_mem_whittakerSet_of_conj h)
    (fun _ h => exists_conj_mem_inverseWhittakerSet h)
    (fun _ h => exists_mem_inverseWhittakerSet_of_conj h)

theorem unequalRankZetaValues_conj (j k : ℕ) [MeasurableSpace (Matrix (Fin j) (Fin (n + 1)) F)]
    (ν : Measure (Matrix (Fin j) (Fin (n + 1)) F))
    (π : Representation ℂ (Langlands.GeneralLinear (n + (j + k + 1) + 1) F) V)
    (σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F) W) :
    unequalRankZetaValues q (ψ.scale (-1)) abv j k μ ν (ConjSpace.rep π) (ConjSpace.rep σ) =
      conjRatFunc '' unequalRankZetaValues q ψ abv j k μ ν π σ :=
  unequalRankValuesOf_conj q abv μ j k ν (fun _ h => exists_conj_mem_whittakerSet h)
    (fun _ h => exists_mem_whittakerSet_of_conj h)
    (fun _ h => exists_conj_mem_inverseWhittakerSet h)
    (fun _ h => exists_mem_inverseWhittakerSet_of_conj h)

theorem unequalRankZetaValuesAt_conj {r : ℕ} (j k : ℕ) (hr : r = n + (j + k + 1))
    [MeasurableSpace (Matrix (Fin j) (Fin (n + 1)) F)]
    (ν : Measure (Matrix (Fin j) (Fin (n + 1)) F))
    (π : Representation ℂ (Langlands.GeneralLinear (r + 1) F) V)
    (σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F) W) :
    unequalRankZetaValuesAt j k hr q (ψ.scale (-1)) abv μ ν (ConjSpace.rep π)
        (ConjSpace.rep σ) =
      conjRatFunc '' unequalRankZetaValuesAt j k hr q ψ abv μ ν π σ := by
  subst hr
  exact unequalRankZetaValues_conj q ψ abv μ j k ν π σ

end ZetaValues

/-! ### L-polynomials -/

section LPolynomials

variable {F : Type uF} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {q : ℕ}
  {ψ : UnitaryAdditiveCharacter F} {abv : AbsoluteValue F ℝ} {n : ℕ}
  [MeasurableSpace (LeftUnipotentQuotient n F)] {μ : Measure (LeftUnipotentQuotient n F)}
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {P : ℂ[X]}

theorem IsEqualRankLPolynomial.conj
    {π : Representation ℂ (Langlands.GeneralLinear (n + 1) F) V}
    {σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F) W}
    (h : IsEqualRankLPolynomial q ψ abv μ π σ P) :
    IsEqualRankLPolynomial q (ψ.scale (-1)) abv μ (ConjSpace.rep π) (ConjSpace.rep σ)
      (P.map (starRingEnd ℂ)) :=
  IsNormalizedGenerator.conj (equalRankZetaValues_conj q ψ abv μ π σ) h

variable [MeasurableSpace F]

/-- Complex conjugation of the pair L-polynomial: `L(s, π̄ × σ̄; ψ⁻¹)` has the conjugate
polynomial of `L(s, π × σ; ψ)`. -/
theorem IsPairLPolynomial.conj {r : ℕ} {ν : AdditiveHaarMeasure F}
    {π : Representation ℂ (Langlands.GeneralLinear (r + 1) F) V}
    {σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F) W}
    (h : IsPairLPolynomial q ψ abv μ ν π σ P) :
    IsPairLPolynomial q (ψ.scale (-1)) abv μ ν (ConjSpace.rep π) (ConjSpace.rep σ)
      (P.map (starRingEnd ℂ)) := by
  by_cases hnr : n < r
  · rw [isPairLPolynomial_of_lt hnr] at h ⊢
    intro j k hr
    exact IsNormalizedGenerator.conj (unequalRankZetaValuesAt_conj q ψ abv μ j k hr _ π σ)
      (h j k hr)
  · by_cases hrn : r = n
    · subst hrn
      rw [isPairLPolynomial_self] at h ⊢
      exact h.conj
    · exact absurd h (not_isPairLPolynomial_of_lt (by omega))

end LPolynomials

section Padic

variable {p : ℕ} [Fact p.Prime]

theorem IsPadicPairLPolynomial.conj {F : PadicField.{uF} p}
    {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
    {ν : letI := F.canonicalTopologicalData.topology; letI := borel F.Carrier
      AdditiveHaarMeasure F.Carrier}
    {r n : ℕ} {V : Type uV} {W : Type uW} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (Langlands.GeneralLinear (r + 1) F.Carrier) V}
    {σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F.Carrier) W} {P : ℂ[X]}
    (h : IsPadicPairLPolynomial F ψ ν π σ P) :
    letI := F.canonicalTopologicalData.topology
    letI := F.canonicalTopologicalData.valuativeRel
    letI := F.canonicalTopologicalData.localField
    IsPadicPairLPolynomial F (ψ.scale (-1)) ν (ConjSpace.rep π) (ConjSpace.rep σ)
      (P.map (starRingEnd ℂ)) := by
  let := F.canonicalTopologicalData.topology
  let := F.canonicalTopologicalData.valuativeRel
  let := F.canonicalTopologicalData.localField
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let := borel (Langlands.GeneralLinear (n + 1) F.Carrier)
  let : BorelSpace (Langlands.GeneralLinear (n + 1) F.Carrier) := ⟨rfl⟩
  let := borel (upperUnipotent (n + 1) F.Carrier)
  let : BorelSpace (upperUnipotent (n + 1) F.Carrier) := ⟨rfl⟩
  let := borel (LeftUnipotentQuotient n F.Carrier)
  obtain ⟨hex, hP⟩ := h
  exact ⟨hex, fun μ hμ => (hP μ hμ).conj⟩

theorem IsPadicSymmetricLPolynomial.conj {F : PadicField.{uF} p}
    {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
    {ν : letI := F.canonicalTopologicalData.topology; letI := borel F.Carrier
      AdditiveHaarMeasure F.Carrier}
    {r n : ℕ} {V : Type uV} {W : Type uW} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (Langlands.GeneralLinear (r + 1) F.Carrier) V}
    {σ : Representation ℂ (Langlands.GeneralLinear (n + 1) F.Carrier) W} {P : ℂ[X]}
    (h : IsPadicSymmetricLPolynomial F ψ ν π σ P) :
    letI := F.canonicalTopologicalData.topology
    letI := F.canonicalTopologicalData.valuativeRel
    letI := F.canonicalTopologicalData.localField
    IsPadicSymmetricLPolynomial F (ψ.scale (-1)) ν (ConjSpace.rep π) (ConjSpace.rep σ)
      (P.map (starRingEnd ℂ)) := by
  unfold IsPadicSymmetricLPolynomial at h ⊢
  split_ifs at h ⊢
  · exact h.conj
  · exact h.conj

end Padic

end Langlands.RankinSelberg
