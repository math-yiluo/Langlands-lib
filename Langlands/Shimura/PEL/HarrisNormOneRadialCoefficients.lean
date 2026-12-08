import Langlands.Shimura.PEL.HarrisActualWittCasimir
import Langlands.Shimura.PEL.HarrisFinitePartInfinitesimalCharacterProof
import Langlands.Shimura.PEL.HarrisGKDeterminationCompact
import Langlands.Shimura.PEL.HarrisKottwitzNormOneRealRestriction
import Langlands.Shimura.PEL.HarrisNormOneGroupChart
import Langlands.Shimura.Unitary.HarrisBallCoefficientLp
import Langlands.Shimura.Unitary.HarrisBallCoefficientDecay
import Langlands.Shimura.Unitary.HarrisStabilizerExponential
import Langlands.Shimura.Unitary.HarrisUnitaryReindex
import Langlands.Shimura.Unitary.HarrisWittSplitLocalFiniteness

/-! # Radial decay of the Harris discrete-series coefficients -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure Topology UniversalEnvelopingAlgebra
open Langlands.Analysis Langlands.Archimedean Langlands.FiniteVectors
open Langlands.Algebra.RankOneMatrix
open scoped Classical InnerProductSpace Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)
  (P : RealRepresentation.{u,v,w,h} D C)
  {J : Type} [Fintype J] [DecidableEq J] (re : (E →+* ℝ) ≃ J)

local notation "n" => (r + 2 : ℕ)
local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "G₊" => normOneUnitary σ
local notation "H" => HarrisUnitaryGroup n J (re d)
local notation "K" => harrisUnitaryCompact n J (re d)
local notation "V" => P.finitePart.toSubmodule
local notation "j" => P.finitePart.toSubmodule.subtype
local notation "e₀" => D.harrisNormOneGroupChart C
local notation "reU" => harrisUnitaryReindex re d
local notation "e" => (e₀).trans (reU)
local notation "M" => I → Matrix (Fin n) (Fin n) ℂ
local notation "MJ" => J → Matrix (Fin n) (Fin n) ℂ
local notation "φ" => D.complexLieChartEquiv C
local notation "α" => harrisNormOnePairInclusion D C

private local instance : Fintype I := Fintype.ofFinite I
private local instance : MeasurableSpace H := borel _
private local instance : BorelSpace H := ⟨rfl⟩

/-- The multiplier-one Hilbert action in the signature unitary matrix chart. -/
def harrisUnitaryChartAction : H →* (P.Space →L[ℂ] P.Space) :=
  P.action.comp ((normOne σ).subtype.comp ((normOneUnitary σ).subtype.comp (e).symm.toMonoidHom))

local notation "U" => harrisUnitaryChartAction D C P re
local notation "πI" => P.lie.comp (φ).symm.toLieHom
local notation "π" => (πI).comp (harrisLieReindex re n).symm.toLieHom
local notation "πW" => (π).comp (harrisWittLie (re d) r)
local notation "πW₀" => (πI).comp (harrisWittLie d r)

omit [Fintype J] in
theorem isContinuousRepresentation_harrisUnitaryChartAction : IsContinuousRepresentation U := by
  let g : H → G := fun h => ((e).symm h).val.val
  have hg : Continuous g := continuous_subtype_val.comp (continuous_subtype_val.comp (e).symm.continuous)
  exact P.continuous_action.comp ((hg.comp continuous_fst).prodMk continuous_snd)

omit [Fintype J] in
private theorem harrisUnitaryChartAction_unitary (hP : P.IsUnitaryOnNormOne) (g : H) (x y : P.Space) :
    ⟪U g x, U g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  hP ((e).symm g).val x y

private theorem harrisUnitaryChartAction_differentiates
    (Y : HarrisUnitaryLieModel n J (re d)) (x : V) :
    HasDerivAt (fun s : ℝ => U (harrisUnitaryExp n J (re d) (s • Y)) (j x))
      (j (π (harrisUnitaryLieInclusion n J ((harrisUnitaryLieRealForm n J (re d)).incl Y)) x)) 0 := by
  let Y₀ := (harrisMatrixReindex re n).symm (Y : MJ)
  let Z := HarrisUnitaryLieAlgebra.mk Y₀
  have hY := mem_harrisUnitaryLieModel_iff.mp Y.property
  have hY₀ := harrisMatrixReindex_symm_skew re d _ hY
  have hZ : Z ∈ harrisUnitaryRealForm n I d := by
    change Y₀ + harrisArchimedeanInvolution n I d Y₀ = 0
    rw [hY₀, add_neg_cancel]
  obtain ⟨X, hX⟩ := exists_harrisNormOneLieDirection_eq D C Z hZ
  have hmat : D.realMatrixEquiv C (X.val : ℝ ⊗[ℚ] A) = Y₀ :=
    congrArg HarrisUnitaryLieAlgebra.matrices hX
  have hLie := harrisNormOnePairInclusion_lieDirection D C X
  rw [hX] at hLie
  have he (t : ℝ) :
      ((e₀).symm ((reU).symm (harrisUnitaryExp n J (re d) (t • Y)))).val.val =
        D.pointsExp C (t • X.val) := by
    rw [D.harrisNormOneGroupChart_symm_val]
    apply (C.realSimilitudesEquiv D.totallyRealBasis).injective
    rw [MulEquiv.apply_symm_apply]
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      change ((((reU).symm (harrisUnitaryExp n J (re d) (t • Y))).val : Mˣ) : M) =
        D.realMatrixEquiv C (D.realExp C (t • (X.val : ℝ ⊗[ℚ] A)))
      rw [harrisUnitaryReindex_symm_exp_matrix, D.realMatrixEquiv_realExp C, map_smul, hmat]
      change NormedSpace.exp ((harrisMatrixReindex re n).symm (t • (Y : MJ))) = NormedSpace.exp (t • Y₀)
      rw [map_smul]
    · apply Units.ext
      change (1 : ℝ) = Real.exp (((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real (t • X.val))
      rw [map_smul, show ((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real X.val = 0 from
        X.property, smul_zero, Real.exp_zero]
  have hd := P.differentiates X.val x
  convert hd using 1
  · funext t
    change P.action (((e₀).symm ((reU).symm (harrisUnitaryExp n J (re d) (t • Y)))).val.val)
      (x : P.Space) = _
    rw [he]
  · change ((P.lie ((α).lieHom Z)) x : P.Space) = _
    rw [hLie]

variable {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}

omit [Fintype J] in
private theorem isFiniteVector_harrisUnitaryChartAction_iff
    (hχ : HasCentralCharacter σ P.linearAction χ) (x : P.Space) :
    IsFiniteVector (normCompactRepresentation K U) x ↔ x ∈ V := by
  rw [← isFiniteVector_harrisCompactFactor_iff P hχ]
  let ρ := normCompactRepresentation K U
  let ρ₀ := normCompactRepresentation (harrisCompactFactor D C) P.action
  change Module.Finite ℂ (orbitSpan ρ x) ↔ Module.Finite ℂ (orbitSpan ρ₀ x)
  let κ := (harrisUnitaryCompactReindex re d).symm.trans (D.harrisNormOneCompactChart C)
  have hact (k : K) : ρ k x = ρ₀ (κ k) x := by
    let k₀ := (harrisUnitaryCompactReindex re d).symm k
    change P.action ((e₀).symm k₀.val).val.val x = P.action (D.harrisNormOneCompactChart C k₀).val x
    rw [D.harrisNormOneGroupChart_symm_compact, D.harrisNormOneCompactChart_val]
  have heq : orbitSpan ρ x = orbitSpan ρ₀ x := by
    unfold orbitSpan
    congr 1
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨κ k, (hact k).symm⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨l, rfl⟩ := κ.surjective k
      exact ⟨l, hact l⟩
  rw [heq]

omit [Fintype J] in
private theorem memLp_harrisUnitaryChartAction_of_discreteSeries
    (hχ : HasCentralCharacter σ P.linearAction χ) (μ : Measure G₁)
    (hP : P.IsDiscreteSeries μ) (u v : P.Space)
    (hu : IsFiniteVector (normCompactRepresentation K U) u)
    (hv : IsFiniteVector (normCompactRepresentation K U) v) :
    MemLp (fun g : H => ⟪u, U g v⟫_ℂ) 2 ((μ.comap (normOneUnitary σ).subtype).map e) := by
  have hfin := isFiniteVector_harrisUnitaryChartAction_iff D C P re hχ
  let f (g : G₁) := ⟪u, P.action g.val v⟫_ℂ
  have h : MemLp f 2 μ := hP.2 ⟨u, (hfin u).mp hu⟩ ⟨v, (hfin v).mp hv⟩
  have hsub : MemLp (fun g : G₊ => f g.val) 2 (μ.comap (normOneUnitary σ).subtype) :=
    (memLp_comap_normOneUnitary_iff σ μ (f := f)).mpr (h.mono_measure Measure.restrict_le_self)
  let g (z : H) := ⟪u, U z v⟫_ℂ
  have he : MeasurableEmbedding (e : G₊ → H) := (e).toHomeomorph.isClosedEmbedding.measurableEmbedding
  have hEq : g ∘ (e : G₊ → H) = fun z : G₊ => f z.val := by
    funext z
    change ⟪u, P.action ((e).symm (e z)).val.val v⟫_ℂ = f z.val
    rw [ContinuousMulEquiv.symm_apply_apply]
  exact (he.memLp_map_measure_iff (g := g)).mpr (hEq.symm ▸ hsub)

set_option maxHeartbeats 300000 in
private theorem memLp_harrisBallCoefficient_of_discreteSeries
    (hχ : HasCentralCharacter σ P.linearAction χ) (μ : Measure G₁) [IsHaarMeasure μ]
    (hP : P.IsDiscreteSeries μ) (x y : V) :
    MemLp (fun t => harrisBallCoefficient U j t x y) 2 (harrisBallRadialMeasure (r + 1)) := by
  let : Module.Finite ℚ A := D.finite_rat
  let μPlus : Measure G₊ := μ.comap (normOneUnitary σ).subtype
  let μU : Measure H := μPlus.map e
  let : IsHaarMeasure μPlus := isHaarMeasure_comap_normOneUnitary σ μ
  let : IsHaarMeasure μU := (e).isHaarMeasure_map _
  have hUc := isContinuousRepresentation_harrisUnitaryChartAction D C P re
  have hU := harrisUnitaryChartAction_unitary D C P re hP.1
  have hfin := isFiniteVector_harrisUnitaryChartAction_iff D C P re hχ
  let boost (t : ℝ) : H := harrisBallBoost J (re d) r t
  have hrad :
      MemLp (fun t : ℝ => ⟪x.val, U (boost t) y.val⟫_ℂ) 2 (harrisBallRadialMeasure (r + 1)) :=
    (memLp_compactFiniteCoefficients_iff_harrisBallBoost μU U hUc hU
      (p := 2) (by norm_num) (by norm_num)).mp
        (memLp_harrisUnitaryChartAction_of_discreteSeries D C P re hχ μ hP) x.val y.val
        ((hfin x.val).mpr x.property) ((hfin y.val).mpr y.property)
  have hm : Continuous (fun t => harrisBallCoefficient U j t x y) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_harrisBallCoefficient U j
        (((π).comp (harrisUnitaryLieInclusion n J)).toLinearMap) hU
        (harrisUnitaryChartAction_differentiates D C P re) t x y).continuousAt
  exact hrad.congr_norm hm.aestronglyMeasurable
    (ae_of_all _ fun t => norm_inner_symm x.val (U (boost t) y.val))

private theorem compactWitt_mem_orbitSubrepresentation (x : V)
    (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Z ∈ compact (0 : Fin n) (Fin.last (r + 1)))
    (v : V) (hv : v ∈ (orbitSubrepresentation P.compactAction x).toSubmodule) :
    πW₀ Z v ∈ (orbitSubrepresentation P.compactAction x).toSubmodule := by
  let W := orbitSubrepresentation P.compactAction x
  let T := W.toSubmodule.comap ((LinearMap.applyₗ (R := ℂ) v).comp (πI).toLinearMap)
  have hK : (harrisPair n I d).kAlgebra.toSubmodule ≤ T := by
    have hcomp : (harrisPair n I d).IsCompatible := harrisPair_isCompatible
    rw [← hcomp.span_tangent, Submodule.span_le]
    rintro Y ⟨γ, hγ⟩
    change πI Y v ∈ W.toSubmodule
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro ℓ hℓ
    have hD := P.isGKModule.2.2.1 (fun t => (D.archimedeanCentralizerChartEquiv C).symm (γ t))
      ((φ).symm Y) (D.archimedeanPair_tangent_of_matrix_tangent C hγ) v ℓ
    have hzero :
        (fun t => ℓ (P.compactAction ((D.archimedeanCentralizerChartEquiv C).symm (γ t)) v)) =
          fun _ => 0 :=
      funext fun t => (Submodule.mem_dualAnnihilator ℓ).mp hℓ _
        (W.apply_mem_toSubmodule _ hv)
    rw [hzero] at hD
    exact hD.unique (hasDerivAt_const 0 0)
  exact hK ((harrisWittLie_mem_kAlgebra d r Z).mpr hZ)

/-- On the positive radial ray the normalized matrix coefficient of the
Harris discrete series decays exponentially. -/
theorem hasHalfLineExponentialDecay_harrisNormOneRadialCoefficient
    (hχ : HasCentralCharacter σ P.linearAction χ) (μ : Measure G₁) [IsHaarMeasure μ]
    (hP : P.IsDiscreteSeries μ) (x y : V) :
    HasHalfLineExponentialDecay (harrisBallNormalizedCoefficientMap U j y x) := by
  let W := (orbitSubrepresentation P.compactAction x).toSubmodule
  let : FiniteDimensional ℂ W := P.isGKModule.1 x
  have hx : x ∈ W := self_mem_orbitSpan P.compactAction x
  let c₀ := D.harrisActualWittCasimir C
  obtain ⟨c, hc⟩ := harrisFinitePartInfinitesimalCharacter D C χ P hχ c₀.val c₀.property
  have hwitt : πW = πW₀ := by
    apply LieHom.ext
    intro Z
    change πI ((harrisLieReindex re n).symm (harrisWittLie (re d) r Z)) = πI (harrisWittLie d r Z)
    rw [harrisLieReindex_symm_witt]
  have hLift : lift ℂ (πW₀) = (lift ℂ P.lie).comp (D.harrisActualWittEnveloping C) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext Y v
    simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
      D.harrisActualWittEnveloping_generator, lift_ι_apply, CentralSimpleUnitaryData.harrisActualWittLie]
  have hC : lift ℂ (πW) (traceSquare n) = c • 1 := by
    rw [hwitt, hLift, AlgHom.comp_apply, ← D.harrisActualWittCasimir_val C]
    exact hc.trans (Algebra.algebraMap_eq_smul_one _)
  have hS := mapsTo_positiveCoinvariantSplit_harrisWittSplitSubmodule (πW) W
    (fun Z hZ v hv => by rw [hwitt]; exact compactWitt_mem_orbitSubrepresentation D C P x Z hZ v hv) c hC
  exact hasHalfLineExponentialDecay_harrisBallNormalizedCoefficientMap_of_splitSubmodule U j π
    (harrisUnitaryChartAction_unitary D C P re hP.1) (harrisUnitaryChartAction_differentiates D C P re)
    (harrisWittSplitSubmodule (πW) W) hS
    (memLp_harrisBallCoefficient_of_discreteSeries D C P re hχ μ hP) x y
    (mem_harrisWittSplitSubmodule_of_mem (πW) W hx)

end Langlands.Shimura.KottwitzReal
