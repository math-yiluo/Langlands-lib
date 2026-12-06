import Langlands.Shimura.Unitary.HarrisAutomorphicChartRestriction
import Langlands.Shimura.Unitary.HarrisUnitaryQuotientHaarPairing
import Langlands.Shimura.Unitary.HarrisUnitaryQuotientPolynomialKernels
import Langlands.Shimura.Unitary.HarrisNormOneCasimir
import Langlands.Shimura.Unitary.SimilitudeCentralScalarDerivative
import Langlands.Shimura.Unitary.SimilitudeAutomorphicCharacterOccurrence
import Langlands.Representation.Archimedean.GKModuleFiniteKernelComplements

/-! # Invariant complements for fixed-character Harris automorphic forms -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical TensorProduct ComplexConjugate Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution KottwitzReal Langlands.QuotientIntegration
open Langlands.Archimedean.GKModuleOrthogonal

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower E F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "𝔲" => HarrisUnitaryLieModel n I d
local notation "Gf" => (D.rationalInvolution).FiniteAdelicPoints
local notation "ν" => (D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real
local notation "z" => D.positiveRealScalarStabilizer C

/-- At every compact open level and positive real scalar character, every submodule stable
under the archimedean centralizer and the complexified Lie algebra has a complement stable
under both actions. -/
abbrev HarrisAutomorphicInvariantComplementsStatement : Prop :=
  D.IsDivision → ∀ (U : CompactOpenLevel Gf) (χ : positiveRealScalars →* ℂˣ),
    D.automorphicCharacterLevelHasInvariantComplements C z
      (D.positiveRealScalarStabilizer_commute C) (D.positiveRealScalarStabilizer_ad C) U.subgroup χ

section FixedLevel

variable [finiteA : Module.Finite ℚ A] [towerF : IsScalarTower ℚ F A] [divisionA : Fact D.IsDivision]
  (U : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints) (χ : positiveRealScalars →* ℂˣ)

local notation "Forms" => fixedVectors (R := ℂ) (V := D.automorphicCharacterForms C z χ)
  (D.automorphicCharacterFiniteAction C z χ) U.subgroup
local notation "πf" => D.automorphicCharacterLevelLieAction C z χ
  (D.positiveRealScalarStabilizer_ad C) U.subgroup
local notation "ρf" => D.automorphicCharacterLevelKAction C z χ
  (D.positiveRealScalarStabilizer_commute C) U.subgroup
local notation "compactInclusion" => (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom.comp
  (harrisUnitaryCompactInclusion n I d)
local notation "Δ(" i ")" => D.normalizedChartLattice C U i
local notation "restrictCharts" => D.harrisAutomorphicChartRestriction C χ U

private local instance : Fintype I := Fintype.ofFinite I

local instance (i : D.NormalizedChartIndex U) : CompactSpace (LeftQuotient (Δ(i))) :=
  D.compactSpace_chartUnitaryLattice C (Fact.out : D.IsDivision) U i.out.1 i.out.2

omit finiteA towerF divisionA in
private theorem chartLattice_discrete (i : D.NormalizedChartIndex U) :
    IsDiscrete (Δ(i) : Set (HarrisUnitaryGroup n I d)) :=
  isDiscrete_iff_discreteTopology.mpr (D.discreteTopology_chartUnitaryLattice C U _ i.out.2)

local notation "B(" i ")" => harrisUnitaryQuotientHaarPairing (Δ(i)) (D.chartLattice_discrete C U i)

section Pairing

variable [Fintype (D.NormalizedChartIndex U)]

/-- Sum of the Haar pairings after restriction to the finitely many compact components. -/
private def chartPairing : Forms →ₗ[ℂ] Forms →ₗ⋆[ℂ] ℂ where
  toFun f :=
    { toFun g := ∑ i, B(i) (restrictCharts f i) (restrictCharts g i)
      map_add' g h := by simp only [map_add, Pi.add_apply, Finset.sum_add_distrib]
      map_smul' c g := by
        simp only [map_smul, Pi.smul_apply, map_smulₛₗ, Finset.smul_sum] }
  map_add' f g := by
    ext h
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, Pi.add_apply,
      Finset.sum_add_distrib]
  map_smul' c f := by
    ext h
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, Pi.smul_apply,
      RingHom.id_apply, Finset.smul_sum]

private theorem chartPairing_definite (f : Forms)
    (hf : D.chartPairing C U χ f f = 0) : f = 0 := by
  have hr := congrArg Complex.reCLM hf
  change Complex.reCLM (∑ i, B(i) (restrictCharts f i) (restrictCharts f i)) = Complex.reCLM 0 at hr
  rw [map_sum, map_zero] at hr
  have hnonneg (i : D.NormalizedChartIndex U) :
      0 ≤ Complex.reCLM (B(i) (restrictCharts f i) (restrictCharts f i)) :=
    harrisUnitaryQuotientHaarPairing_re_nonneg _ _ _
  apply D.harrisAutomorphicChartRestriction_injective C χ U
  rw [map_zero]
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnonneg j).mp hr i (Finset.mem_univ _)
  exact harrisUnitaryQuotientHaarPairing_eq_zero_of_re_eq_zero _ _ _ h

/-- A real norm-one derivative on fixed-level forms is skew-adjoint for the
compact component pairing. -/
private theorem chartPairing_normOneDirectional (X : LinearMap.ker ν) (f g : Forms) :
    D.chartPairing C U χ (πf ((1 : ℂ) ⊗ₜ[ℝ] X.val) f) g =
      -D.chartPairing C U χ f (πf ((1 : ℂ) ⊗ₜ[ℝ] X.val) g) := by
  change ∑ i, B(i) (restrictCharts (πf ((1 : ℂ) ⊗ₜ[ℝ] X.val) f) i) (restrictCharts g i) =
    -(∑ i, B(i) (restrictCharts f i) (restrictCharts (πf ((1 : ℂ) ⊗ₜ[ℝ] X.val) g) i))
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.harrisAutomorphicChartRestriction_normOneDirectional C χ U X f i,
    D.harrisAutomorphicChartRestriction_normOneDirectional C χ U X g i]
  exact harrisUnitaryQuotientHaarPairing_realRightAction _ _ _ _ _

end Pairing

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

include finiteA towerF divisionA in
/-- Polynomial kernels on fixed-level forms are finite-dimensional when the
norm-one directions span the kernel of the real multiplier differential. -/
private theorem finiteDimensional_squareSumKernel {m : ℕ} (X : Fin m → LinearMap.ker ν)
    (hX : Submodule.span ℝ (Set.range X) = ⊤) (p : Polynomial ℂ) (hp : p.Monic) :
    Module.Finite ℂ
      (LinearMap.ker (Polynomial.aeval (∑ j, πf ((1 : ℂ) ⊗ₜ[ℝ] (X j).val) ^ 2) p)) := by
  let e := D.normOneRealLieChart C
  let Y : Fin m → 𝔲 := e ∘ X
  have hY : Submodule.span ℝ (Set.range Y) = ⊤ := by
    rw [show Set.range Y = e.toLinearMap '' Set.range X from Set.range_comp _ _,
      ← Submodule.map_span, hX, Submodule.map_top, LinearEquiv.range]
  let T : Module.End ℂ Forms := ∑ j, πf ((1 : ℂ) ⊗ₜ[ℝ] (X j).val) ^ 2
  let T' (i : D.NormalizedChartIndex U) := ∑ j, harrisUnitaryRealRightAction (Δ(i)) (Y j) ^ 2
  let f := restrictCharts
  let fᵢ (i : D.NormalizedChartIndex U) := (LinearMap.proj i).comp f
  have hAction (i : D.NormalizedChartIndex U) (j : Fin m) (v : Forms) :
      fᵢ i (πf ((1 : ℂ) ⊗ₜ[ℝ] (X j).val) v) =
        harrisUnitaryRealRightAction (Δ(i)) (Y j) (fᵢ i v) :=
    D.harrisAutomorphicChartRestriction_normOneDirectional C χ U (X j) v i
  have hT (i : D.NormalizedChartIndex U) (v : Forms) : fᵢ i (T v) = T' i (fᵢ i v) := by
    simp only [T, T', LinearMap.sum_apply, map_sum, pow_two, Module.End.mul_apply, hAction]
  let A₀ := LinearMap.ker (Polynomial.aeval T p)
  let B₀ (i : D.NormalizedChartIndex U) := LinearMap.ker (Polynomial.aeval (T' i) p)
  let f₀ : A₀ →ₗ[ℂ] ∀ i, B₀ i :=
    LinearMap.pi fun i => ((fᵢ i).comp A₀.subtype).codRestrict (B₀ i) (by
      intro v
      apply LinearMap.mem_ker.mpr
      rw [LinearMap.comp_apply, ← intertwines_aeval (fᵢ i) (hT i),
        Submodule.subtype_apply, LinearMap.mem_ker.mp v.2,
        map_zero])
  let : Finite (D.NormalizedChartIndex U) :=
    D.finite_normalizedChartIndex C (Fact.out : D.IsDivision) U
  let (i : D.NormalizedChartIndex U) : FiniteDimensional ℂ (B₀ i) :=
    finiteDimensional_harrisUnitarySmoothQuotient_squareSumKernel (Δ(i)) Y hY p hp
  have : IsNoetherian ℂ (∀ i, B₀ i) :=
    (IsNoetherian.iff_fg (K := ℂ) (V := ∀ i, B₀ i)).mpr inferInstance
  refine Module.Finite.of_injective f₀ ?_
  intro v w h
  apply Subtype.ext
  apply D.harrisAutomorphicChartRestriction_injective C χ U
  funext i
  exact congrArg (fun u : ∀ i, B₀ i => (u i).val) h

local notation "B" => D.chartPairing C U χ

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
private def levelFormToSmooth : Forms →ₗ[ℂ] D.smoothFunctions :=
  (D.automorphicToSmooth C).comp
    (((D.automorphicCharacterForms C z χ).subtype).comp (fixedVectors (R := ℂ)
      (V := D.automorphicCharacterForms C z χ) (D.automorphicCharacterFiniteAction C z χ) U.subgroup).subtype)

omit finiteA towerF divisionA in
/-- A fixed-level form is determined by its underlying smooth function. -/
private theorem levelFormToSmooth_injective :
    Function.Injective (D.levelFormToSmooth C U χ) := by
  intro v w h
  exact Subtype.ext (Subtype.ext (D.automorphicToSmooth_injective C h))

omit finiteA towerF divisionA in
/-- The smooth embedding intertwines the complexified Lie actions. -/
private theorem levelFormToSmooth_lie (x : D.complexLieAlgebra) (v : Forms) :
    D.levelFormToSmooth C U χ (πf x v) = D.smoothLie C x (D.levelFormToSmooth C U χ v) :=
  rfl

omit finiteA towerF divisionA in
/-- The positive real scalar subgroup acts on forms of character `χ` through `χ`. -/
private theorem levelK_positiveRealScalar (r : positiveRealScalars) (v : Forms) :
    ρf (z r) v = (χ r : ℂ) • v := by
  apply Subtype.ext
  apply Subtype.ext
  exact v.1.2 r

section PairingAdjoints

variable [Fintype (D.NormalizedChartIndex U)]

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
      (restrictCharts (ρf (compactInclusion k₁) x) i)
      (restrictCharts (ρf (compactInclusion k₁) y) i) =
    ∑ i, harrisUnitaryQuotientHaarPairing _ _
      (restrictCharts x i)
      (restrictCharts y i)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.harrisAutomorphicChartRestriction_compact C χ U k₁ x i,
    D.harrisAutomorphicChartRestriction_compact C χ U k₁ y i,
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
      D.chartPairing_normOneDirectional C U χ ⟨P, hP⟩ v w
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

end PairingAdjoints

omit finiteA towerF divisionA in
private theorem levelSquareSum_locallyFinite {m : ℕ} (Y : Fin m → D.realLieAlgebra)
    (J : Finset (Fin m)) (hJ : ∀ j ∈ J, Y j ∈ D.archimedeanCentralizerLie C)
    (hcenter : (∑ i, D.harrisEnvelopingSquare (Y i) -
        (2 : ℂ) • ∑ j ∈ J, D.harrisEnvelopingSquare (Y j)) ∈
      Subalgebra.center ℂ D.EnvelopingAlgebra) (v : Forms) :
    ∃ p : Polynomial ℂ, p.Monic ∧
      Polynomial.aeval (∑ j, πf ((1 : ℂ) ⊗ₜ[ℝ] Y j) ^ 2) p v = 0 := by
  have hTsmooth (w : Forms) :
      D.levelFormToSmooth C U χ ((∑ j, πf ((1 : ℂ) ⊗ₜ[ℝ] Y j) ^ 2) w) =
        D.smoothHarrisSquareSum C Y (D.levelFormToSmooth C U χ w) := by
    rw [D.smoothHarrisSquareSum_eq]
    simp only [LinearMap.sum_apply, map_sum, pow_two, Module.End.mul_apply,
      levelFormToSmooth_lie, CentralSimpleUnitaryData.smoothLie_tmul, one_smul]
  obtain ⟨⟨⟨_, _⟩, hK⟩, hZ⟩ := D.automorphicToSmooth_mem C v.1.1
  obtain ⟨p, hp, hpv⟩ :=
    D.exists_monic_aeval_smoothHarrisSquareSum C Y J hJ hcenter _ hK hZ
  refine ⟨p, hp, D.levelFormToSmooth_injective C U χ ?_⟩
  rw [intertwines_aeval (D.levelFormToSmooth C U χ) hTsmooth, map_zero]
  exact hpv

include finiteA towerF divisionA in
private theorem levelHasInvariantComplements :
    D.automorphicCharacterLevelHasInvariantComplements C z
      (D.positiveRealScalarStabilizer_commute C) (D.positiveRealScalarStabilizer_ad C) U.subgroup χ := by
  let : Finite (D.NormalizedChartIndex U) :=
    D.finite_normalizedChartIndex C (Fact.out : D.IsDivision) U
  let : Fintype (D.NormalizedChartIndex U) := Fintype.ofFinite _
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
    D.chartPairing_normOneDirectional C U χ (X j) x y
  have hT (x y : Forms) : B (T x) y = B x (T y) := by
    simp only [T, LinearMap.sum_apply, map_sum, pow_two, Module.End.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hskew, hskew, neg_neg]
  have hAnn (v : Forms) : ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval T p v = 0 :=
    D.levelSquareSum_locallyFinite C U χ Y J hJ hcenter v
  have hFinite (p : Polynomial ℂ) (hp : p.Monic) :
      Module.Finite ℂ (LinearMap.ker (Polynomial.aeval T p)) :=
    D.finiteDimensional_squareSumKernel C U χ X hX p hp
  have hstable (U' : Submodule ℂ Forms) (hU : ∀ x : D.complexLieAlgebra, ∀ v ∈ U', πf x v ∈ U') :
      ∀ v ∈ U', T v ∈ U' := by
    intro v hv
    simp only [T, LinearMap.sum_apply, pow_two, Module.End.mul_apply]
    exact U'.sum_mem fun j _ => hU _ _ (hU _ _ hv)
  have hdef := D.chartPairing_definite C U χ
  have hGroup := D.pairing_levelK C U χ
  have hLie := D.pairing_lie C U χ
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

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance : AddCommGroup (D.automorphicCharacterForms C z χ) := Submodule.addCommGroup _

private local instance : AddCommGroup Forms := Submodule.addCommGroup _

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "inc" => (D.actualUnitaryPairInclusion C).lieHom

/-- The complexified unitary Lie algebra acts on fixed-character, fixed-level forms by
restriction from the actual archimedean Lie algebra. -/
abbrev harrisLevelUnitaryLieAction : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ Forms :=
  (πf).comp inc

local notation "πQ" => D.harrisLevelUnitaryLieAction C U χ

include finiteA towerF divisionA in
/-- The norm-one square sum has finite-dimensional monic polynomial kernels, and each form
is killed by a monic polynomial in it. Subtracting twice the square sum over compact
directions gives an operator commuting with the norm-one Lie algebra. -/
theorem exists_harrisLevelForms_centralCasimir :
    ∃ (J : Type) (_ : Fintype J) (Y' : J → 𝔲) (T : Module.End ℂ Forms),
      (∀ j, HarrisUnitaryLieAlgebra.mk (Y' j : M) ∈ harrisUnitaryCompactLie n I d) ∧
      (∀ (x : HarrisUnitaryLieAlgebra n I) (b : Forms),
        (T - (2 : ℂ) • ∑ j, πQ (HarrisUnitaryLieAlgebra.mk (Y' j : M)) ^ 2) (πQ x b) =
          πQ x ((T - (2 : ℂ) • ∑ j, πQ (HarrisUnitaryLieAlgebra.mk (Y' j : M)) ^ 2) b)) ∧
      (∀ p : Polynomial ℂ, p.Monic → Module.Finite ℂ (LinearMap.ker (Polynomial.aeval T p))) ∧
      (∀ b : Forms, ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval T p b = 0) := by
  have hn : 0 < n := Nat.zero_lt_of_lt C.rank_gt_one
  obtain ⟨m, Y, J, hspan, hJ, hcenter⟩ := D.exists_harrisNormOneAdaptedCasimir C hn
  let X : Fin m → LinearMap.ker ν := fun i =>
    ⟨Y i, hspan ▸ Submodule.subset_span ⟨i, rfl⟩⟩
  have hX : Submodule.span ℝ (Set.range X) = ⊤ := by
    apply Submodule.map_injective_of_injective (LinearMap.ker ν).injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    exact hspan
  let T : Module.End ℂ Forms := ∑ i, πf ((1 : ℂ) ⊗ₜ[ℝ] Y i) ^ 2
  let Y' : J → 𝔲 := fun j => D.normOneRealLieChart C (X j)
  let Z (j : J) := HarrisUnitaryLieAlgebra.mk (Y' j : M)
  have hZ (j : J) : inc (Z j) = (1 : ℂ) ⊗ₜ[ℝ] Y j := by
    change (D.complexLieChartEquiv C).symm (harrisUnitaryLieInclusion n I (Z j)) = _
    rw [← D.normOneRealLieChart_complexInclusion C (X j), LieEquiv.symm_apply_apply]
  have hZc (j : J) : Z j ∈ harrisUnitaryCompactLie n I d := by
    change harrisUnitaryLieInclusion n I (Z j) ∈ harrisKAlgebra n I d
    rw [← D.normOneRealLieChart_complexInclusion C (X j),
      ← D.complexLieChartEquiv_map_centralizer C]
    exact ⟨_, LieSubalgebra.subset_lieSpan ⟨⟨Y j, hJ j j.2⟩, rfl⟩, rfl⟩
  refine ⟨J, inferInstance, Y', T, hZc, ?_, D.finiteDimensional_squareSumKernel C U χ X hX,
    D.levelSquareSum_locallyFinite C U χ Y J hJ hcenter⟩
  let Ω := T - (2 : ℂ) • ∑ j, πQ (Z j) ^ 2
  let Ωenv := ∑ i, D.harrisEnvelopingSquare (Y i) -
    (2 : ℂ) • ∑ j ∈ J, D.harrisEnvelopingSquare (Y j)
  let f := D.levelFormToSmooth C U χ
  have hsquare (y : D.realLieAlgebra) (b : Forms) :
      f ((πf ((1 : ℂ) ⊗ₜ[ℝ] y) ^ 2) b) =
        D.envelopingAction C (D.harrisEnvelopingSquare y) (f b) := by
    simp only [pow_two, Module.End.mul_apply, f, levelFormToSmooth_lie, D.smoothLie_tmul C,
      one_smul, D.envelopingAction_harrisEnvelopingSquare C]
  have hΩ (b : Forms) : f (Ω b) = D.envelopingAction C Ωenv (f b) := by
    simp only [Ω, T, Ωenv, _root_.map_sub, _root_.map_smul, _root_.map_sum, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.sum_apply, harrisLevelUnitaryLieAction,
      LieHom.comp_apply, hZ, hsquare]
    rw [Finset.sum_coe_sort J (fun j => D.envelopingAction C (D.harrisEnvelopingSquare (Y j)) (f b))]
  have hLie (x : HarrisUnitaryLieAlgebra n I) (b : Forms) :
      f (πQ x b) = D.envelopingAction C (UniversalEnvelopingAlgebra.ι ℂ (inc x)) (f b) := by
    rw [D.envelopingAction_ι C]
    rfl
  intro x b
  apply D.levelFormToSmooth_injective C U χ
  change f (Ω (πQ x b)) = f (πQ x (Ω b))
  rw [hΩ, hLie, hLie, hΩ, ← Module.End.mul_apply, ← Module.End.mul_apply,
    ← _root_.map_mul, ← _root_.map_mul, Subalgebra.mem_center_iff.mp hcenter]

end FixedLevel

/-- Compact arithmetic charts yield invariant complements at all levels and characters. -/
theorem harrisAutomorphicInvariantComplements : D.HarrisAutomorphicInvariantComplementsStatement C := by
  intro hD U χ
  let : Module.Finite ℚ A := D.finite_rat
  let : IsScalarTower ℚ F A := isScalarTower_rat F A
  let : Fact D.IsDivision := ⟨hD⟩
  exact D.levelHasInvariantComplements C U χ

end Langlands.Shimura.CentralSimpleUnitaryData
