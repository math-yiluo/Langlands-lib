import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.Representation.RealReductive.InducedCompactPictureConjugationTrace
import Langlands.Representation.RealReductive.InducingCharacterTermInvarianceProof
import Langlands.Representation.RealReductive.ParabolicLeviConjugationIntegral

/-! # The finite-dimensional induced trace as a regular fibre integral -/

noncomputable section

open Function Langlands.Analysis.OperatorIdeals MeasureTheory MeasureTheory.Measure
open scoped CompactlySupported ENNReal InnerProductSpace NNReal

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

theorem HilbertRepresentation.continuous_operatorTrace_action {G : Type v} [Group G]
    [TopologicalSpace G] (π : HilbertRepresentation.{v, w} G) [FiniteDimensional ℂ π.Space] :
    Continuous (fun g => operatorTrace (π.action g)) := by
  let b := stdOrthonormalBasis ℂ π.Space
  simp_rw [operatorTrace_eq_sum_diagonal b]
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.inner (π.continuous_action.comp (continuous_id.prodMk continuous_const))

namespace ParabolicPair

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)
  (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

local notation "L" => P.leviSlice
local notation "N" => P.nilradicalSubgroup
local notation "K" => R.maximalCompact

private def leviSliceLeviHom : L →* P.leviSubgroup where
  toFun z := ⟨(z : R.zeroGroup), z.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The pointwise inducing trace times the exponential character, restricted to the Levi slice. -/
def finiteDimensionalInducingClassFunction (z : L) : ℂ :=
  let l := P.leviSliceLeviHom z
  Complex.exp (ν (P.splitCoord l)) * operatorTrace (δ.action (P.zeroLeviPart l))

theorem finiteDimensionalInducingClassFunction_apply (z : L) :
    let l : P.leviSubgroup := ⟨(z : R.zeroGroup), z.property⟩
    P.finiteDimensionalInducingClassFunction δ ν z =
      Complex.exp (ν (P.splitCoord l)) * operatorTrace (δ.action (P.zeroLeviPart l)) :=
  rfl

variable [FiniteDimensional ℂ δ.Space]

theorem continuous_finiteDimensionalInducingClassFunction :
    Continuous (P.finiteDimensionalInducingClassFunction δ ν) := by
  have hl : Continuous P.leviSliceLeviHom :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hν : Continuous (fun X : P.splitPart => ν X) :=
    (ν : P.splitPart →ₗ[ℝ] ℂ).continuous_of_finiteDimensional
  exact (Complex.continuous_exp.comp (hν.comp (P.continuous_splitCoord.comp hl))).mul
    (δ.continuous_operatorTrace_action.comp (P.continuous_zeroLeviPart.comp hl))

theorem finiteDimensionalInducingClassFunction_conj (y z : L) :
    P.finiteDimensionalInducingClassFunction δ ν (y * z * y⁻¹) =
      P.finiteDimensionalInducingClassFunction δ ν z := by
  have htrace (g h : P.zeroLeviSubgroup) :
      operatorTrace (δ.action (h * g * h⁻¹)) = operatorTrace (δ.action g) := by
    have ht := (operatorTraceCyclicity δ.Space δ.Space (δ.action g) (δ.action h) (δ.action h⁻¹)
      (isTraceClass_of_finiteDimensional _)).2.2
    simpa only [← ContinuousLinearMap.mul_def, ← map_mul, inv_mul_cancel, mul_one] using ht
  dsimp only [finiteDimensionalInducingClassFunction]
  rw [map_mul P.leviSliceLeviHom, map_mul P.leviSliceLeviHom, map_inv P.leviSliceLeviHom,
    P.splitCoord_mul_mul_inv, map_mul P.zeroLeviPart, map_mul P.zeroLeviPart,
    map_inv P.zeroLeviPart, htrace]

omit [FiniteDimensional ℂ δ.Space] in
private theorem coordinateIntegrand_eq_comp_inv (f : C_c(R.zeroGroup, ℂ)) :
    P.leviConjugationCoordinateIntegrand (P.finiteDimensionalInducingClassFunction δ ν) f =
      P.inducedCompactPictureConjugationIntegrand δ ν f ∘
        (fun p : (L × N) × K => (p.2⁻¹, p.1.1, p.1.2⁻¹)) := by
  funext p
  let k := (R.maximalCompactZeroGroupEquiv p.2 : R.zeroGroup)
  let n : R.zeroGroup := ⟨p.1.2, P.nilradicalSubgroup_le_zeroGroup p.1.2.property⟩
  let z := p.1.1
  have hx : P.leviConjugation (P.leviConjugationRepresentative p) =
      P.leviNilradicalConjugation (p.2⁻¹, p.1.1, p.1.2⁻¹) := by
    rw [leviConjugationRepresentative, leviConjugationParameter, P.leviConjugation_mk]
    dsimp only [leviNilradicalConjugation]
    have hk : (R.maximalCompactZeroGroupEquiv p.2⁻¹ : R.zeroGroup) = k⁻¹ := by
      rw [map_inv, Subgroup.coe_inv]
    rw [hk]
    change (n * k)⁻¹ * (z : R.zeroGroup) * (n * k) =
      (k⁻¹ * n⁻¹) * (z : R.zeroGroup) * (k⁻¹ * n⁻¹)⁻¹
    rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv]
  rw [leviConjugationCoordinateIntegrand, hx, comp_apply, inducedCompactPictureConjugationIntegrand,
    P.finiteDimensionalInducingClassFunction_apply δ ν, Complex.exp_add, Complex.ofReal_exp]
  ring

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]

set_option maxHeartbeats 600000 in
/-- With finite-dimensional unitary inducing data, the trace is the integral of
the sum of the quotient weights over the regular Levi conjugation branches. -/
theorem hasTraceOn_leviConjugationFiberSum (hR : R.IsConnectedRealPoints) (hδ : δ.IsUnitary)
    (μ : Measure R.zeroGroup) (μL : Measure L) (μN : Measure N)
    [IsHaarMeasure μ] [IsHaarMeasure μL] [IsHaarMeasure μN]
    {χ : R.splitComponent →* ℂˣ} (f : TestFunction R χ) :
    let a := P.finiteDimensionalInducingClassFunction δ ν
    let F := Analysis.restrictedFiberSum P.leviConjugation P.leviConjugationRegularSet
      (P.leviConjugationIntegrand a (P.finiteDimensionalInducingClassFunction_conj δ ν)
        (fun g : R.zeroGroup => f.val (g : G)))
    Integrable F μ ∧ HasTraceOn (P.normalizedInduction δ ν).action R.zeroGroup μ f
      (∫ g, F g ∂μ) := by
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let : LocallyCompactSpace L := P.isClosed_leviSlice.locallyCompactSpace
  let : SecondCountableTopology L :=
    TopologicalSpace.Subtype.secondCountableTopology (L : Set R.zeroGroup)
  let : LocallyCompactSpace N := P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : SecondCountableTopology N := P.nilradicalExpHomeomorph.symm.secondCountableTopology
  let : μN.IsMulRightInvariant := P.isMulRightInvariant_nilradical μN
  let : μN.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μN
  let dk := R.maximalCompactHaar
  let : dk.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant dk
  let μJ := μL.withDensity P.leviNilradicalLangDensity
  let : SigmaFinite μJ := SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  let a := P.finiteDimensionalInducingClassFunction δ ν
  let hI := connectedRealPointsInnerType A G R hR
  let w := globalTestWeight (R.zeroReductive hI) (globalTestFunction_restrictToZeroGroup hI f)
  let e : (L × N) × K ≃ᵐ K × (L × N) :=
    MeasurableEquiv.prodComm.trans
      ((MeasurableEquiv.inv K).prodCongr ((MeasurableEquiv.refl L).prodCongr (MeasurableEquiv.inv N)))
  have he : MeasurePreserving e ((μJ.prod μN).prod dk) (dk.prod (μJ.prod μN)) :=
    ((measurePreserving_inv dk).prod ((MeasurePreserving.id μJ).prod
      (measurePreserving_inv μN))).comp Measure.measurePreserving_swap
  obtain ⟨c, _, hμ, ht⟩ :=
    P.exists_pos_map_and_hasTraceOn_inducedCompactPictureConjugationIntegrand δ ν μL μN μ hR hδ
  obtain ⟨hi, htr⟩ := ht f
  have heq : P.leviConjugationCoordinateIntegrand a w =
      P.inducedCompactPictureConjugationIntegrand δ ν w ∘ e :=
    P.coordinateIntegrand_eq_comp_inv δ ν w
  have hi' : Integrable (P.leviConjugationCoordinateIntegrand a w) ((μJ.prod μN).prod dk) :=
    heq ▸ he.integrable_comp_of_integrable hi
  obtain ⟨hfi, hint⟩ := P.integrable_leviConjugationFiberSum a
    (P.finiteDimensionalInducingClassFunction_conj δ ν) w hR
    (P.continuous_finiteDimensionalInducingClassFunction δ ν) w.continuous.measurable μ μL μN c hμ hi'
  have heint : (∫ p, P.leviConjugationCoordinateIntegrand a w p ∂((μJ.prod μN).prod dk)) =
      ∫ p, P.inducedCompactPictureConjugationIntegrand δ ν w p ∂(dk.prod (μJ.prod μN)) := by
    rw [heq]
    exact he.integral_comp' (P.inducedCompactPictureConjugationIntegrand δ ν w)
  rw [heint] at hint
  exact ⟨hfi, hint.symm ▸ htr⟩

end ParabolicPair

end Langlands.RealReductive
