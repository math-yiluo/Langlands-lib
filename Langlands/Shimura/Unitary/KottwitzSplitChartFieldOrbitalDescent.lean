import Langlands.BaseChange.TwistedCharacter.SemisimpleCyclicProductOrbitalTransfer
import Langlands.BaseChange.TwistedCharacter.SemisimpleMatrixOrbitalDescent
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.Shimura.Unitary.KottwitzSplitChartCyclicFactor

/-! # Field orbital descent for one split chart factor -/

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.JacquetLanglands Langlands.Unramified
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.HarmonicAnalysis.UnitConjugation

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

local instance subgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (J : Subgroup G) : BorelSpace J :=
  Subtype.borelSpace (· ∈ J)

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] padicFieldCharZero splitGeometricBaseAlgebra extensionAlgebraInst
  extensionScalarTowerInst factorAlgebra factorFieldAlgebra factorField_isScalarTower
  heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  factorTopology factor_isModuleTopology factor_isTopologicalRing

variable {D : TestDatum.{u, v, w, uU} c θ nfun j}
variable {q : FinitePlacesAbove K (rationalPrimePlace p)}
variable {e : q.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p}

namespace SplitChartCyclicFactor

variable (C : SplitChartCyclicFactor D q e)

local notation "F" => PadicField.Carrier (splitPlaceField q)
local notation "L" => PadicField.Carrier (factorField D q e)
local notation "R" =>
  HeightOneSpectrum.adicCompletion K (Subtype.val q) ⊗[BaseField p] D.extension.field.Carrier
local notation "G" => GeneralLinear n L
local notation "H" => GeneralLinear n R

/-- The fixed matrix algebra for the twisted adjoint at the ordered product. -/
abbrev fieldFixedAlgebra (z : H) : Subalgebra F (Matrix (Fin n) (Fin n) L) :=
  adjointFixedAlgebra (twistedAdjointAlgEquiv C.frobenius (C.orderedProduct z))

local notation "S[" z "]" => fieldFixedAlgebra C z

/-- Inclusion of the fixed-algebra units into the field matrix group. -/
def fieldUnitEmbedding (z : H) : (S[z])ˣ →* G :=
  Units.map (fieldFixedAlgebra C z).val.toMonoidHom

local notation "J[" z "]" => fieldUnitEmbedding C z

/-- A fixed-algebra unit perturbs the first coordinate in the cyclic product. -/
def fieldSliceLift (z : H) (u : (S[z])ˣ) : H :=
  C.groupEquiv.symm (Fin.cons (J[z] u * C.groupEquiv z 0) (Fin.tail (C.groupEquiv z)))

omit [Module.Finite ℚ A] in
@[simp] theorem fieldSliceLift_one (z : H) : C.fieldSliceLift z 1 = z := by
  simp only [fieldSliceLift, map_one, one_mul, Fin.cons_self_tail,
    ContinuousMulEquiv.symm_apply_apply]

omit [Module.Finite ℚ A] in
@[simp] theorem orderedProduct_fieldSliceLift (z : H) (u : (S[z])ˣ) :
    C.orderedProduct (C.fieldSliceLift z u) = J[z] u * C.orderedProduct z := by
  unfold orderedProduct fieldSliceLift
  simp only [ContinuousMulEquiv.apply_symm_apply, List.ofFn_succ, List.prod_cons,
    Fin.cons_zero, Fin.cons_succ, Fin.tail, mul_assoc]

/-- The first coordinate identifies the tensor and field twisted stabilizers. -/
def fieldCentralizerEquiv (z : H) :
    sigmaCentralizer (factorFrobeniusOver D q) n z ≃ₜ*
      sigmaCentralizer C.frobenius n (C.orderedProduct z) :=
  cyclicProductCentralizerEquiv C.groupEquiv
    (entrywiseAut (factorFrobeniusOver D q) n) (entrywiseAut C.frobenius n)
    (cyclicProductGLCoordinates_shift C.algebraEquiv C.continuous_toFun
      C.continuous_invFun C.shift)
    (cyclicProductGLCoordinates_wrap C.algebraEquiv C.continuous_toFun
      C.continuous_invFun C.wrap) z

variable (z : GeneralLinear n (q.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier))
variable [MeasurableSpace (GeneralLinear n (q.1.adicCompletion K ⊗[BaseField p]
    D.extension.field.Carrier))]
  [BorelSpace (GeneralLinear n (q.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier))]
  [MeasurableSpace (fieldFixedAlgebra C z)ˣ] [BorelSpace (fieldFixedAlgebra C z)ˣ]

/-- Uniform descent of the tensor orbital integrals to a test on the field fixed algebra.
The stabilizer measures are compared by their pushforwards to the field matrix group. -/
def HasFieldOrbitalDescent (μH : Measure H) (μS : Measure (S[z])ˣ)
    (f : SchwartzBruhat H) : Prop :=
  letI : MeasurableSpace G := borel G
  letI : IsTopologicalRing (S[z]) := inferInstanceAs (IsTopologicalRing (S[z]).toSubring)
  ∃ (V : Set (S[z])), IsOpen V ∧ 0 ∈ V ∧ (∀ b ∈ V, IsUnit (1 + b)) ∧
    ∃ (W : Set (Fin n → F)), IsClopen W ∧ normCoefficients C.isCyclicAlgebra (C.orderedProduct z) ∈ W ∧
    ∃ b : SchwartzBruhat (S[z]),
      ∀ (u : (S[z])ˣ), u.val - 1 ∈ V →
        let z' := C.fieldSliceLift z u
        let y' := C.orderedProduct z'
        normCoefficients C.isCyclicAlgebra y' ∈ W →
        HasSemisimpleCyclicNorm C.frobenius C.degree y' →
        let J := sigmaCentralizer (factorFrobeniusOver D q) n z'
        let T := conjugationCentralizer (u.val - 1)
        ∀ (μJ : Measure J) [μJ.IsHaarMeasure] [μJ.IsMulRightInvariant]
          (μT : Measure T) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
          (νJ : Measure (LeftQuotient J)) (νT : Measure (LeftQuotient T)),
          IsCompatible J μH μJ νJ → IsCompatible T μS μT νT →
          μJ.map (fun x : J => ((C.fieldCentralizerEquiv z') x).val) =
            μT.map (fun x : T => J[z] x.val) →
          (∀ a : SchwartzBruhat (S[z]), Integrable (orbitalIntegrand (u.val - 1) a) νT) →
          twistedOrbitalIntegral (entrywiseAut (factorFrobeniusOver D q) n) z' νJ f =
            ∫ t, orbitalIntegrand (u.val - 1) b t ∂νT

set_option maxHeartbeats 600000 in
omit [Module.Finite ℚ A] in
/-- Semisimplicity of the cyclic norm gives field orbital descent for the tensor factor. -/
theorem exists_fieldOrbitalDescent (hN : HasSemisimpleCyclicNorm C.frobenius C.degree
    (C.orderedProduct z)) (μH : Measure H) [μH.IsHaarMeasure]
    (μS : Measure (S[z])ˣ) [μS.IsHaarMeasure] (f : SchwartzBruhat H) :
    C.HasFieldOrbitalDescent z μH μS f := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField _
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _
  let := LocalFieldTopology.secondCountableTopology F
  let := LocalFieldTopology.totallyDisconnectedSpace F
  let : IsModuleTopology F L := PadicField.padicTowerModuleTopology p _ _
  let : Module.Finite F L := C.isCyclicAlgebra.1
  let : T2Space L := (finiteAlgebraTopology F L).1
  let : LocallyCompactSpace G :=
    (generalLinear_isLocallyProfinite_of_finiteAlgebra («F» := F) (E := L) n).locallyCompactSpace
  let : SecondCountableTopology G :=
    generalLinear_secondCountable_of_finiteAlgebra («F» := F) (E := L) n
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : IsTopologicalRing (S[z]) := inferInstanceAs (IsTopologicalRing (S[z]).toSubring)
  obtain ⟨μ, hμ, hκ⟩ := exists_isHaarMeasure_measurePreserving_pi C.groupEquiv μH
  let : μ.IsHaarMeasure := hμ
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  let : μ.InnerRegular := inferInstance
  let : μ.IsMulRightInvariant := generalLinear_haar_rightInvariant L n μ
  let : μ.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μ
  let φ := cyclicProductFieldTest C.algebraEquiv C.continuous_toFun C.continuous_invFun μ f
  have hdesc := exists_cyclicSliceOrbitalDescent_of_cyclicNorm C.isCyclicAlgebra
    (C.orderedProduct z) hN μ μS φ
  unfold HasCyclicSliceOrbitalDescent at hdesc
  obtain ⟨V, hV, hV0, hVu, W, hW, hWz, b, hb⟩ := hdesc
  refine ⟨V, hV, hV0, hVu, W, hW, hWz, b, ?_⟩
  intro u hu z' y' hW' hN' J T μJ _ _ μT _ _ νJ νT hJ hT hm hi
  have hy : y' = J[z] u * C.orderedProduct z := C.orderedProduct_fieldSliceLift z u
  have hWs : normCoefficients C.isCyclicAlgebra (J[z] u * C.orderedProduct z) ∈ W := by
    rwa [← hy]
  let Z := sigmaCentralizer C.frobenius n y'
  have hz : SliceOrbitalComparison J[z] μ μS (u.val - 1) b Z
      (twistedOrbitFunction (entrywiseAut C.frobenius n) y' φ) := by
    unfold Z
    rw [hy]
    exact @hb u hu hWs
  let a := C.fieldCentralizerEquiv z'
  let μZ : Measure Z := μJ.map a
  let : μZ.IsHaarMeasure := a.isHaarMeasure_map μJ
  let : μZ.IsMulRightInvariant := isMulRightInvariant_map a μJ
  have hclosed : IsClosed (Z : Set G) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul (continuous_entrywiseAut C.frobenius n))
      continuous_const
  let : LocallyCompactSpace Z := hclosed.locallyCompactSpace
  let : TopologicalSpace.PseudoMetrizableSpace G := inferInstance
  let : TopologicalSpace.PseudoMetrizableSpace Z :=
    hclosed.isClosedEmbedding_subtypeVal.isEmbedding.isInducing.pseudoMetrizableSpace
  let : μZ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μZ
  obtain ⟨νZ, hZ, hval⟩ := exists_cyclicProductFieldQuotient
    C.algebraEquiv C.continuous_toFun C.continuous_invFun C.shift C.wrap C.isCyclicAlgebra
    μ μH hκ z' hN' μJ νJ hJ f
  have hmZ : μZ.map Subtype.val = μT.map (fun x : T => J[z] x.val) := by
    change (μJ.map a).map Subtype.val = _
    have ha : Measurable (a : J → Z) := a.continuous.measurable
    rw [Measure.map_map measurable_subtype_coe ha]
    exact hm
  have hcompare := @hz
    (inferInstanceAs (MeasurableSpace Z)) (subgroupBorelSpace Z)
    (inferInstanceAs (MeasurableMul Z))
    (inferInstanceAs (MeasurableSpace T)) (subgroupBorelSpace T)
    (inferInstanceAs (MeasurableMul T))
    (leftQuotientMeasurableSpace Z) (leftQuotient_borelSpace Z)
    (leftQuotientMeasurableSpace T) (leftQuotient_borelSpace T)
    μZ inferInstance inferInstance inferInstance μT inferInstance inferInstance νZ νT
    hZ hT hmZ hi
  exact hval.trans hcompare.2

end SplitChartCyclicFactor

end Langlands.Shimura.KottwitzLocal
