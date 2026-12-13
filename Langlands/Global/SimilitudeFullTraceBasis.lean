import Langlands.Global.SimilitudeFullTraceReduction
import Langlands.Global.SpecialUnitaryBasisHaar

noncomputable section

open MeasureTheory MeasureTheory.Measure Module NumberField Set
  Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Shimura
  Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints
  Langlands.GroupScheme Langlands.QuotientIntegration
open scoped ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global.RationalLattice
open scoped TensorProduct

private theorem map_prod_cancel {G H K L M : Type*}
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace K]
    [MeasurableSpace L] [MeasurableSpace M]
    (μ : Measure G) (ν : Measure K) [SFinite ν] (c d : ℝ≥0) (hd : d ≠ 0)
    {f : G → H} {g : H × K → L} {j : L → M}
    (hf : Measurable f) (hg : Measurable g) (hj : Measurable j) :
    ((((d⁻¹ • μ).map f).prod (d • (c • ν))).map g).map j =
      c • (((μ.map f).prod ν).map g).map j := by
  rw [Measure.map_smul _ hf.aemeasurable, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, inv_mul_cancel₀ hd, one_smul, Measure.prod_smul_right,
    Measure.map_smul _ hg.aemeasurable, Measure.map_smul _ hj.aemeasurable]

private theorem sFinite_smul_haar {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] (P : TopologicalSpace.PositiveCompacts G) (c : ℝ≥0∞) :
    SFinite (c • Measure.haarMeasure P) := by
  let : SigmaFinite (Measure.haarMeasure P) := SigmaFinite.of_isFiniteMeasureOnCompacts _
  infer_instance

open scoped CategoryTheory.MonObj
attribute [local instance] finiteAdelicBorel
variable {B : Type} [Ring B] [Nontrivial B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : CompleteSpace A := FiniteDimensional.complete ℝ A

private local instance (σ ρ : AlgebraInvolution ℚ B) :
    MeasurableSpace (σ.realSpecialUnitaryUnits ρ) := borel _
private local instance (σ ρ : AlgebraInvolution ℚ B) :
    BorelSpace (σ.realSpecialUnitaryUnits ρ) := ⟨rfl⟩

private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
private local instance (ρ : AlgebraInvolution ℚ B) : SecondCountableTopology ρ.realSlice := by
  let : SecondCountableTopology (ρ.Points ℝ) :=
    KottwitzLocal.points_secondCountableTopology ρ ℝ
  exact TopologicalSpace.Subtype.secondCountableTopology _
private local instance (ρ : AlgebraInvolution ℚ B) : SecondCountableTopology ρ.FiniteAdelicPoints :=
  let : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
  KottwitzLocal.points_secondCountableTopology ρ Af
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance (ρ : AlgebraInvolution ℚ B) : LocallyCompactSpace ρ.FiniteAdelicPoints :=
  ρ.points_locallyCompactSpace Af

variable {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B)
  {σ : AlgebraInvolution ℚ B} {hσ : σ.IsSecondKind} {a : Bˣ} {ha : σ (a : B) = a}
  {Λ : Subring B} (C : σ.FiniteTwistTraceCylinders hσ a ha Λ)

local notation "τ" => AlgebraInvolution.hermitianTwist σ a ha
local notation "F" => AlgebraInvolution.rationalFixedCenter σ
local notation "E" => RationalCenter B

private local instance : FiniteDimensional F B := Module.Finite.of_restrictScalars_finite ℚ F B

local notation "U" => UnitaryAlgebra.groupScheme E (asFirstKind σ.overRationalFixedCenter)
local notation "U'" => UnitaryAlgebra.groupScheme E
  (asFirstKind (AlgebraInvolution.adjoint σ.overRationalFixedCenter a ha))
variable (hΛ : σ.IsStableOrder Λ)
local notation "e" => AlgebraInvolution.normMultiplierSliceKernelSpecialUnitaryEquiv b σ hσ
local notation "e'" =>
  AlgebraInvolution.twistNormMultiplierSliceKernelSpecialUnitaryEquiv b σ hσ a ha
local notation "Eprod" => σ.rationalNormMultiplierSliceKernelProductEquiv b hσ
local notation "Eprod'" => σ.rationalTwistNormMultiplierSliceKernelProductEquiv b hσ a ha
local notation "eI" => σ.rationalNormMultiplierRealKernelEquiv hσ
local notation "eI'" => σ.rationalTwistNormMultiplierRealKernelEquiv hσ a ha
local notation "pF" => rationalFiniteNormMultiplierMap σ hσ
local notation "qF" => rationalTwistFiniteNormMultiplierMap σ hσ a ha
local notation "pI" => MonoidHom.comp (rationalNormMultiplierMap σ hσ ℝ)
  (Subgroup.subtype (realSlice σ))
local notation "qI" => MonoidHom.comp (rationalTwistNormMultiplierMap σ hσ ℝ a ha)
  (Subgroup.subtype (realSlice (τ)))
private local instance : MeasurableSpace (pI).ker := borel _
private local instance : BorelSpace (pI).ker := ⟨rfl⟩
private local instance : MeasurableSpace (qI).ker := borel _
private local instance : BorelSpace (qI).ker := ⟨rfl⟩
private local instance : MeasurableSpace (pF).ker := borel _
private local instance : BorelSpace (pF).ker := ⟨rfl⟩
private local instance : MeasurableSpace (qF).ker := borel _
private local instance : BorelSpace (qF).ker := ⟨rfl⟩

/-- The adelic product formed from the real basis measure and a given finite measure. -/
def specialUnitaryBasisProduct {n : ℕ} (β : Basis (Fin n) ℚ σ.rationalSpecialUnitaryLie)
    (ν : Measure (pF).ker) : Measure (AdelicGroupPoints F U) :=
  ((((σ.realSpecialUnitaryBasisHaar σ β).map (eI).symm).prod ν).map (Eprod).symm).map e

/-- The corresponding basis product for the hermitian twist. -/
def twistSpecialUnitaryBasisProduct {n : ℕ} (β : Basis (Fin n) ℚ (τ).rationalSpecialUnitaryLie)
    (ν : Measure (qF).ker) : Measure (AdelicGroupPoints F U') :=
  ((((σ.realSpecialUnitaryBasisHaar (τ) β).map (eI').symm).prod ν).map (Eprod').symm).map e'

set_option maxHeartbeats 1500000 in
theorem FiniteTwistTraceCylinders.specialUnitaryBasisProduct_eq_fullTrace
    {n : ℕ} (β : Basis (Fin n) ℚ σ.rationalSpecialUnitaryLie) :
    specialUnitaryBasisProduct b (hσ := hσ) β
      (realRationalGramFactor (σ.rationalSpecialUnitaryLieTraceForm.toMatrix β).det •
        (C.kernelProductScale • C.kernelHaar hΛ.fg hΛ.span)) =
      C.fullSpecialUnitaryTraceHaar b hΛ := by
  let : LocallyCompactSpace (pF).ker :=
    (σ.isClosed_rationalNormMultiplierMap_ker hσ b Af).locallyCompactSpace
  let : SecondCountableTopology (pF).ker := TopologicalSpace.Subtype.secondCountableTopology _
  let : SFinite (C.kernelHaar hΛ.fg hΛ.span) := by apply sFinite_smul_haar
  have hd := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero β).mp
    σ.rationalSpecialUnitaryLieTraceForm_nondegenerate
  exact map_prod_cancel (σ.realSpecialUnitaryTraceHaar σ) (C.kernelHaar hΛ.fg hΛ.span)
    C.kernelProductScale _ (realRationalGramFactor_pos hd).ne' (eI).symm.continuous.measurable
    (Eprod).symm.continuous.measurable (e).continuous.measurable

set_option maxHeartbeats 1500000 in
theorem FiniteTwistTraceCylinders.twistSpecialUnitaryBasisProduct_eq_fullTrace
    {n : ℕ} (β : Basis (Fin n) ℚ (τ).rationalSpecialUnitaryLie) :
    twistSpecialUnitaryBasisProduct b (hσ := hσ) (a := a) (ha := ha) β
      (realRationalGramFactor ((τ).rationalSpecialUnitaryLieTraceForm.toMatrix β).det •
        (C.kernelProductScale • C.twistKernelHaar hΛ.fg hΛ.span)) =
      C.fullTwistSpecialUnitaryTraceHaar b hΛ := by
  let : LocallyCompactSpace (qF).ker :=
    (σ.isClosed_rationalTwistNormMultiplierMap_ker hσ b Af a ha).locallyCompactSpace
  let : SecondCountableTopology (qF).ker := TopologicalSpace.Subtype.secondCountableTopology _
  let : SFinite (C.twistKernelHaar hΛ.fg hΛ.span) := by apply sFinite_smul_haar
  have hd := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero β).mp
    (τ).rationalSpecialUnitaryLieTraceForm_nondegenerate
  exact map_prod_cancel (σ.realSpecialUnitaryTraceHaar (τ)) (C.twistKernelHaar hΛ.fg hΛ.span)
    C.kernelProductScale _ (realRationalGramFactor_pos hd).ne' (eI').symm.continuous.measurable
    (Eprod').symm.continuous.measurable (e').continuous.measurable

end Langlands.Shimura.AlgebraInvolution
