import Langlands.Shimura.Unitary.HarrisClozelGeometricMatchedUnits
import Langlands.Shimura.Unitary.HarrisClozelUnitaryNormRepresentatives
import Langlands.Global.CompactDiscreteQuotientUnimodularityProof

/-! # Compatible measures for the two geometric expansions -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2400000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported TensorProduct

namespace Langlands.Shimura.HarrisClozel

open private instIsMulRightInvariantMapCentralizer' from Langlands.Shimura.Unitary.HarrisClozelGeometricMatchedUnits


open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution
open scoped CategoryTheory.MonObj

set_option linter.unusedSectionVars false

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (hG₀ : D.rationalUnitaryGroupScheme.IsConnectedReductive)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Nd" => normOneSubgroup F Gd
local notation "Γ" => rationalNormOneSubgroup F Gd
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)
local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "N₀" => normOneSubgroup ℚ G₀
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀
local notation "θN" =>
  MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (divisionNormOneInvolution D))

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

attribute [local instance] instIsMulRightInvariantMapCentralizer'

/-- A regular bi-invariant Haar measure on the subgroup together with compatible
quotient measures for its orbit and its rational volume. -/
def HasDivisionGeometricMeasures (C : Subgroup Nd) : Prop :=
  ∃ (μC : Measure C) (ν : Measure (LeftQuotient C))
    (νΓ : Measure (LeftQuotient ((Γ).subgroupOf C)))
    (_ : μC.IsHaarMeasure) (_ : μC.Regular) (_ : μC.IsMulRightInvariant),
    IsCompatible C (Measure.haar : Measure Nd) μC ν ∧
    IsCompatible ((Γ).subgroupOf C) μC Measure.count νΓ

/-- Every rational twisted centralizer admits geometric measures, including
those with singular twisted norm. -/
theorem hasDivisionGeometricMeasures_twistedCentralizer (hG : IsConnectedReductive Gd) (z : Γ) :
    HasDivisionGeometricMeasures (twistedCentralizer θN (z : Nd)) := by
  let C := twistedCentralizer θN (z : Nd)
  let R := (Γ).subgroupOf C
  have hC : IsClosed (C : Set Nd) :=
    isClosed_twistedCentralizer θN (divisionNormOneInvolution D).continuous _
  have hΓ := isDiscrete_rationalNormOneSubgroup F Gd
  have hR : IsDiscrete (R : Set C) :=
    hΓ.preimage continuous_subtype_val.continuousOn Subtype.val_injective
  let : DiscreteTopology R := SetLike.isDiscrete_iff_discreteTopology.mp hR
  let : CompactSpace (LeftQuotient Γ) :=
    (divisionAlgebraUnitsCompactQuotient F A (isDivision_of_divisionRing D) hG).1
  have hcompact : CompactSpace (LeftQuotient R) :=
    compactSpace_twistedCentralizerQuotient Γ θN (divisionNormOneInvolution D).continuous
      (fun x hx => (divisionNormOneInvolution_mem_rationalNormOneSubgroup_iff D x).2 hx) z
  let : BorelSpace C := Subtype.borelSpace (· ∈ C)
  let : BorelSpace R := Subtype.borelSpace (· ∈ R)
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let : PolishSpace C := hC.polishSpace
  let : SecondCountableTopology C := TopologicalSpace.Subtype.secondCountableTopology (C : Set Nd)
  let : SecondCountableTopology R := TopologicalSpace.Subtype.secondCountableTopology (R : Set C)
  let : (Measure.haar : Measure Nd).IsMulRightInvariant :=
    normOneHaarRightInvariant F Gd hG.smooth hG.connectedSpace
  let μC : Measure C := Measure.haar
  let : μC.IsMulRightInvariant := compactDiscreteQuotientHaarRightInvariant C R hR hcompact
  let : (Measure.count : Measure R).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete
      toIsMulLeftInvariant := inferInstance
      open_pos := fun _ _ hU => Measure.count_ne_zero hU }
  obtain ⟨ν, hν⟩ := compatibleMeasureExists C hC (Measure.haar : Measure Nd) μC
  obtain ⟨νΓ, hνΓ⟩ := compatibleMeasureExists R (R.isClosed_of_isDiscrete hR) μC Measure.count
  exact ⟨μC, ν, νΓ, inferInstance, inferInstance, inferInstance, hν, hνΓ⟩

/-- The centralizer defining the fibre measures is the centralizer of the principal
norm-one point, with no regularity requirement. -/
theorem divisionNormOneFibreCentralizer_eq_principal (δ : Aˣ) :
    divisionNormOneFibreCentralizer D δ = twistedCentralizer θN (divisionRationalNormOne F A δ) := by
  ext g
  change twistedConj (D.involution.baseChange (Adeles E)).inverseUnits (coord g.val)
      (baseChangeUnit (Adeles E) δ) = baseChangeUnit (Adeles E) δ ↔
    twistedConj θN g (divisionRationalNormOne F A δ) = divisionRationalNormOne F A δ
  rw [← coord_divisionRationalNormOne (F := F) (E := E) δ ,
    ← coord_twistedConj_normOne, MulEquiv.apply_eq_iff_eq,
    Subtype.val_inj]

theorem hasDivisionGeometricMeasures_fibre (hG : IsConnectedReductive Gd) (δ : Aˣ) :
    HasDivisionGeometricMeasures (divisionNormOneFibreCentralizer D δ) := by
  rw [divisionNormOneFibreCentralizer_eq_principal]
  exact hasDivisionGeometricMeasures_twistedCentralizer D hG ⟨_, ⟨_, rfl⟩⟩

/-- The transported division centralizer measure on the unitary side admits a
compatible quotient measure. -/
theorem exists_isCompatible_divisionUnitaryOrbit (hG : IsConnectedReductive Gd)
    (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] (q : Γ₀)
    (hq : ((rationalNormOneEquiv D q : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (μC : Measure (divisionNormOneFibreCentralizer D δ)) [μC.IsHaarMeasure] [μC.Regular]
    [μC.IsMulRightInvariant] :
    ∃ ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) (q : N₀))),
      IsCompatible (twistedCentralizer (MonoidHom.id N₀) (q : N₀)) (Measure.haar : Measure N₀)
        (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG q hq) μC) ν := by
  let e := divisionUnitaryCentralizerEquiv D hG₀ δ hG q hq
  let : (Measure.haar : Measure N₀).IsMulRightInvariant :=
    normOneHaarRightInvariant ℚ G₀ hG₀.smooth hG₀.connectedSpace
  have : (Measure.map e μC).IsHaarMeasure := e.isHaarMeasure_map μC
  have : (Measure.map e μC).Regular := Measure.Regular.map e.toHomeomorph
  exact compatibleMeasureExists _
    (isClosed_twistedCentralizer _ continuous_id _) (Measure.haar : Measure N₀) (Measure.map e μC)

end Langlands.Shimura.HarrisClozel
