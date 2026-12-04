import Langlands.Shimura.PEL.HarrisTaylorCMComponentPairing
import Langlands.Shimura.PEL.HarrisTaylorCMComponentPolynomialKernels
import Langlands.Shimura.Unitary.HarrisNormOneCasimir
import Langlands.Shimura.Unitary.SimilitudeCentralScalarDerivative
import Langlands.Shimura.Unitary.SimilitudeAutomorphicCharacterOccurrence
import Langlands.Shimura.Unitary.HarrisUnitaryRelativeCohomology
import Langlands.Representation.Archimedean.GKModuleFiniteKernelComplements

/-! # Invariant complements for fixed-character Harris automorphic forms -/

noncomputable section

open NumberField Algebra
open scoped Classical TensorProduct ComplexConjugate Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal Langlands.QuotientIntegration
open Langlands.Archimedean.GKModuleOrthogonal

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (χ : positiveRealScalars →* ℂˣ) {U : SmallCMLevel D}

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "ν" => (D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real
local notation "z" => D.positiveRealScalarStabilizer C
local notation "Kf" => (inverseOpposite U.obj).subgroup
local notation "Forms" => fixedVectors (R := ℂ) (V := D.automorphicCharacterForms C z χ)
  (D.automorphicCharacterFiniteAction C z χ) Kf
local notation "πf" => D.automorphicCharacterLevelLieAction C z χ
  (D.positiveRealScalarStabilizer_ad C) Kf
local notation "ρf" => D.automorphicCharacterLevelKAction C z χ
  (D.positiveRealScalarStabilizer_commute C) Kf
local notation "compactInclusion" => (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom.comp
  (harrisUnitaryCompactInclusion n I d)

local instance cmHarrisInvariantComplementsFintypeEmb : Fintype I := Fintype.ofFinite I

variable (S : CMHarrisCompactComponents D C U)

local instance cmHarrisInvariantComplementsFintypeIndex : Fintype S.index := @Fintype.ofFinite _ S.finite_index

local notation "Δ(" S "," i ")" => cmHarrisComponentLattice D C U ((S).archimedean i) ((S).finiteAdelic i)

local instance cmHarrisInvariantComplementsCompact (i : S.index) :
    CompactSpace (LeftQuotient (Δ(S, i))) := S.compact i

local notation "B" => cmHarrisAutomorphicComponentPairing D C χ S

private theorem intertwines_aeval {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (f : V →ₗ[ℂ] W)
    {T : Module.End ℂ V} {T' : Module.End ℂ W}
    (h : ∀ v, f (T v) = T' (f v)) (p : Polynomial ℂ) (v : V) :
    f (Polynomial.aeval T p v) = Polynomial.aeval T' p (f v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Module.End.mul_apply,
      Module.algebraMap_end_apply, map_smul]
    congr 1
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]

private theorem sesq_smul_smul {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (P : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (c : ℂ) (x y : V) :
    P (c • x) (c • y) = c * conj c * P x y := by
  have h1 : P (c • x) = c • P x := _root_.map_smul P c x
  have h2 : P x (c • y) = conj c • P x y := LinearMap.map_smulₛₗ (P x) c y
  rw [h1, LinearMap.smul_apply, h2, smul_eq_mul, smul_eq_mul]
  ring

private theorem sesq_neg_conj_smul {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (P : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (a : ℂ) (x y : V) :
    P x ((-(starRingEnd ℂ) a) • y) = a * -P x y := by
  rw [map_smulₛₗ, map_neg, Complex.conj_conj, smul_eq_mul]
  ring

/-- The underlying smooth adelic function of a fixed-level form of character `χ`. -/
def cmHarrisLevelFormToSmooth : Forms →ₗ[ℂ] D.smoothFunctions :=
  (D.automorphicToSmooth C).comp
    (((D.automorphicCharacterForms C z χ).subtype).comp (fixedVectors (R := ℂ)
      (V := D.automorphicCharacterForms C z χ) (D.automorphicCharacterFiniteAction C z χ) Kf).subtype)

omit [IsCMField F] in
/-- A fixed-level form is determined by its underlying smooth function. -/
theorem cmHarrisLevelFormToSmooth_injective :
    Function.Injective (cmHarrisLevelFormToSmooth D C χ (U := U)) := by
  intro v w h
  exact Subtype.ext (Subtype.ext (D.automorphicToSmooth_injective C h))

omit [IsCMField F] in
/-- The smooth embedding intertwines the complexified Lie actions. -/
theorem cmHarrisLevelFormToSmooth_lie (x : D.complexLieAlgebra) (v : Forms) :
    cmHarrisLevelFormToSmooth D C χ (πf x v) = D.smoothLie C x (cmHarrisLevelFormToSmooth D C χ v) :=
  rfl

omit [IsCMField F] in
/-- The positive real scalar subgroup acts on forms of character `χ` through `χ`. -/
private theorem levelK_positiveRealScalar (r : positiveRealScalars) (v : Forms) :
    ρf (z r) v = (χ r : ℂ) • v := by
  apply Subtype.ext
  apply Subtype.ext
  exact v.1.2 r

/-- The archimedean stabilizer action scales the component pairing. -/
private theorem pairing_levelK (k : D.archimedeanCentralizer C) :
    ∃ c : ℂ, ∀ x y : Forms, B (ρf k x) (ρf k y) = c * B x y := by
  have hn : 0 < n := Nat.zero_lt_of_lt C.rank_gt_one
  let k' := D.archimedeanCentralizerChartEquiv C k
  let k₁ := harrisKInfinityUnitaryProjection n I d hn k'
  let s := harrisAbsMultiplierRoot n I d k'.1
  have hs : 0 < (s : ℝ) := Real.sqrt_pos.2 (abs_pos.2 (Units.ne_zero _))
  let r : positiveRealScalars := ⟨s, hs⟩
  have hk : k = compactInclusion k₁ * z r := by
    apply (D.archimedeanCentralizerChartEquiv C).injective
    rw [_root_.map_mul, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
    have hz' : D.archimedeanCentralizerChartEquiv C (z r) =
        ⟨harrisSplitCentralScalar n I d s, harrisSplitCentralScalar_mem n I d s⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · apply Units.ext
        exact (D.realMatrixEquiv C).commutes (s : ℝ)
      · rfl
    rw [hz']
    exact (harrisKInfinity_compact_mul_scalar n I d hn k').symm
  have hρ (x : Forms) : ρf k x = (χ r : ℂ) • ρf (compactInclusion k₁) x := by
    rw [hk, _root_.map_mul, Module.End.mul_apply, levelK_positiveRealScalar, map_smul]
  refine ⟨(χ r : ℂ) * conj (χ r : ℂ), fun x y => ?_⟩
  rw [hρ x, hρ y, sesq_smul_smul]
  congr 1
  change ∑ i, harrisUnitaryQuotientHaarPairing _ _
      (cmHarrisAutomorphicSmoothRestriction D C χ S (ρf (compactInclusion k₁) x) i)
      (cmHarrisAutomorphicSmoothRestriction D C χ S (ρf (compactInclusion k₁) y) i) =
    ∑ i, harrisUnitaryQuotientHaarPairing _ _
      (cmHarrisAutomorphicSmoothRestriction D C χ S x i)
      (cmHarrisAutomorphicSmoothRestriction D C χ S y i)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cmHarrisAutomorphicSmoothRestriction_compact D C χ S k₁ x i,
    cmHarrisAutomorphicSmoothRestriction_compact D C χ S k₁ y i,
    harrisUnitaryQuotientHaarPairing_compactAction]

/-- The complexified Lie action has adjoints up to a scalar for the component pairing. -/
private theorem pairing_lie (X : D.complexLieAlgebra) :
    ∃ (Y : D.complexLieAlgebra) (c : ℂ), ∀ v w : Forms,
      B (πf X v) w = B v (πf Y w) + c * B v w := by
  by_cases hzero : ∀ v : Forms, v = 0
  · refine ⟨0, 0, fun v w => ?_⟩
    rw [hzero v, map_zero, map_zero, LinearMap.zero_apply]
    simp
  push Not at hzero
  obtain ⟨v₀, hv₀⟩ := hzero
  have hv₀' : v₀.1 ≠ 0 := fun h => hv₀ (Subtype.ext h)
  obtain ⟨s, hsχ⟩ := D.exists_hasDerivAt_automorphicCentralCharacter C χ v₀.1 hv₀'
  let Zg := D.positiveRealScalarLieGenerator
  have hZ (v : Forms) : πf ((1 : ℂ) ⊗ₜ[ℝ] Zg) v = s • v := by
    apply Subtype.ext
    apply Subtype.ext
    exact D.automorphicLie_positiveRealScalar_eq_smul C χ hsχ v.1
  induction X using TensorProduct.inductionOn with
  | add X₁ X₂ h₁ h₂ =>
    obtain ⟨Y₁, c₁, hY₁⟩ := h₁
    obtain ⟨Y₂, c₂, hY₂⟩ := h₂
    refine ⟨Y₁ + Y₂, c₁ + c₂, fun v w => ?_⟩
    rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hY₁, hY₂, map_add,
      LinearMap.add_apply, map_add]
    ring
  | tmul a X =>
    let P := D.normOneRealLieProjection X
    have hP : P ∈ LinearMap.ker ν := D.lieMultiplier_normOneRealLieProjection X
    have hX : X = P + (ν X / 2) • Zg := by
      rw [show P = X - (ν X / 2) • Zg from D.normOneRealLieProjection_apply X]
      abel
    have htmul : a ⊗ₜ[ℝ] X = a • ((1 : ℂ) ⊗ₜ[ℝ] P) +
        (a * ((ν X / 2 : ℝ) : ℂ)) • ((1 : ℂ) ⊗ₜ[ℝ] Zg) := by
      conv_lhs => rw [hX]
      rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one,
        mul_one, Complex.real_smul, mul_comm]
    have hπ : πf (a ⊗ₜ[ℝ] X) = a • πf ((1 : ℂ) ⊗ₜ[ℝ] P) +
        (a * ((ν X / 2 : ℝ) : ℂ)) • πf ((1 : ℂ) ⊗ₜ[ℝ] Zg) := by
      rw [htmul, map_add, map_smul, map_smul]
    have hπ' : πf ((-(starRingEnd ℂ) a) ⊗ₜ[ℝ] P) =
        (-(starRingEnd ℂ) a) • πf ((1 : ℂ) ⊗ₜ[ℝ] P) := by
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    refine ⟨(-(starRingEnd ℂ) a) ⊗ₜ[ℝ] P, a * ((ν X / 2 : ℝ) : ℂ) * s, fun v w => ?_⟩
    have hskew0 : B (πf ((1 : ℂ) ⊗ₜ[ℝ] P) v) w = -B v (πf ((1 : ℂ) ⊗ₜ[ℝ] P) w) :=
      cmHarrisAutomorphicComponentPairing_normOneDirectional D C χ S ⟨P, hP⟩ v w
    have e1 : B (πf (a ⊗ₜ[ℝ] X) v) w = a * B (πf ((1 : ℂ) ⊗ₜ[ℝ] P) v) w +
        a * ((ν X / 2 : ℝ) : ℂ) * s * B v w := by
      rw [hπ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hZ, smul_smul,
        map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    have e2 : B v (πf ((-(starRingEnd ℂ) a) ⊗ₜ[ℝ] P) w) =
        a * B (πf ((1 : ℂ) ⊗ₜ[ℝ] P) v) w := by
      rw [hπ', LinearMap.smul_apply, hskew0]
      exact sesq_neg_conj_smul B a v _
    exact e1.trans (congrArg (· + a * ((ν X / 2 : ℝ) : ℂ) * s * B v w) e2.symm)

include S in
/-- With a compact component atlas, the fixed-level forms of one positive central character
have simultaneous invariant complements for the archimedean stabilizer and Lie algebra. -/
theorem cmHarrisAutomorphicCharacterLevelHasInvariantComplements :
    D.automorphicCharacterLevelHasInvariantComplements C z
      (D.positiveRealScalarStabilizer_commute C) (D.positiveRealScalarStabilizer_ad C) Kf χ := by
  have hn : 0 < n := Nat.zero_lt_of_lt C.rank_gt_one
  obtain ⟨m, Y, J, hspan, hJ, hcenter⟩ := D.exists_harrisNormOneAdaptedCasimir C hn
  have hYker (i : Fin m) : Y i ∈ LinearMap.ker ν := hspan ▸ Submodule.subset_span ⟨i, rfl⟩
  let X : Fin m → LinearMap.ker ν := fun i => ⟨Y i, hYker i⟩
  have hX : Submodule.span ℝ (Set.range X) = ⊤ := by
    apply Submodule.map_injective_of_injective (LinearMap.ker ν).injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    exact hspan
  let T : Module.End ℂ Forms := ∑ j, πf ((1 : ℂ) ⊗ₜ[ℝ] (X j).val) ^ 2
  have hskew (j : Fin m) (x y : Forms) :=
    cmHarrisAutomorphicComponentPairing_normOneDirectional D C χ S (X j) x y
  have hT (x y : Forms) : B (T x) y = B x (T y) := by
    simp only [T, LinearMap.sum_apply, map_sum, pow_two, Module.End.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hskew, hskew, neg_neg]
  have hTsmooth (v : Forms) : cmHarrisLevelFormToSmooth D C χ (T v) =
      D.smoothHarrisSquareSum C Y (cmHarrisLevelFormToSmooth D C χ v) := by
    rw [CentralSimpleUnitaryData.smoothHarrisSquareSum_eq]
    simp only [T, LinearMap.sum_apply, map_sum, pow_two, Module.End.mul_apply,
      cmHarrisLevelFormToSmooth_lie, CentralSimpleUnitaryData.smoothLie_tmul, one_smul]
    rfl
  have hAnn (v : Forms) : ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval T p v = 0 := by
    have hmem := D.automorphicToSmooth_mem C v.1.1
    obtain ⟨⟨⟨_, _⟩, hK⟩, hZ⟩ := hmem
    obtain ⟨p, hp, hpv⟩ :=
      D.exists_monic_aeval_smoothHarrisSquareSum C Y J hJ hcenter _ hK hZ
    refine ⟨p, hp, cmHarrisLevelFormToSmooth_injective D C χ ?_⟩
    rw [intertwines_aeval (cmHarrisLevelFormToSmooth D C χ) hTsmooth, map_zero]
    exact hpv
  have hFinite (p : Polynomial ℂ) (hp : p.Monic) :
      Module.Finite ℂ (LinearMap.ker (Polynomial.aeval T p)) :=
    finiteDimensional_cmHarrisAutomorphic_squareSumKernel D C χ X S hX p hp
  have hstable (U' : Submodule ℂ Forms) (hU : ∀ x : D.complexLieAlgebra, ∀ v ∈ U', πf x v ∈ U') :
      ∀ v ∈ U', T v ∈ U' := by
    intro v hv
    simp only [T, LinearMap.sum_apply, pow_two, Module.End.mul_apply]
    exact U'.sum_mem fun j _ => hU _ _ (hU _ _ hv)
  have hdef := cmHarrisAutomorphicComponentPairing_definite D C χ S
  have hGroup := pairing_levelK D C χ S
  have hLie := pairing_lie D C χ S
  let : AddCommGroup (D.automorphicCharacterForms C z χ) := Submodule.addCommGroup _
  let : AddCommGroup Forms := Submodule.addCommGroup _
  refine hasInvariantComplements_of_finite_polynomialKernels (V := Forms) B ?_ T ?_ ?_ ?_ ?_ ?_ ?_
  · exact hdef
  · exact hT
  · exact hAnn
  · exact hFinite
  · exact hstable
  · exact hGroup
  · exact hLie

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
