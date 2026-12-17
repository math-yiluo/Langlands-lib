import Langlands.Global.GeneralLinearResidualDatumRegularGaps
import Langlands.Global.GeneralLinearResidualDatumLeviContinuation
import Langlands.Global.GeneralLinearResidualBlockSwapSeparatingPoints

/-! # Finite evaluation of the initial Levi average -/
noncomputable section
open MeasureTheory CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open Langlands.Analysis CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
open GeneralLinearStandardFamily StandardParabolicFamily PrimitiveAdelicHeight
open Langlands.Automorphic.GroupSchemeFunctions PositiveRealTorus
open CuspidalPairPoles (IsTrivialOnSplitCentre)

/-- On a finite family of integrable functions and its span one fixed finite
sum of point values computes the integral. -/
theorem exists_integral_eq_finite_evaluation {Y : Type*} [MeasurableSpace Y] {ν₀ : Measure Y}
    {m : ℕ} {v : Fin m → Y → ℂ} (hv : ∀ j, Integrable (v j) ν₀) :
    ∃ (n : ℕ) (x : Fin n → Y) (a : Fin n → ℂ), ∀ f ∈ Submodule.span ℂ (Set.range v),
      Integrable f ν₀ ∧ (∫ z, f z ∂ν₀) = ∑ j, a j * f (x j) := by
  let W := Submodule.span ℂ (Set.range v)
  let : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have hi (f : Y → ℂ) (hf : f ∈ W) : Integrable f ν₀ := by
    induction hf using Submodule.span_induction with
    | mem _ h => obtain ⟨j, rfl⟩ := h; exact hv j
    | zero => exact integrable_zero _ _ _
    | add _ _ _ _ ha hb => exact ha.add hb
    | smul c _ _ h => exact h.smul c
  let e (x : Y) : Module.Dual ℂ W := (LinearMap.proj x).comp W.subtype
  have hsep (w : W) (hw : ∀ x, e x w = 0) : w = 0 := Subtype.ext (funext hw)
  let L : Module.Dual ℂ W :=
    { toFun := fun w => ∫ z, w.val z ∂ν₀
      map_add' := fun f g => integral_add (hi _ f.property) (hi _ g.property)
      map_smul' := fun c f => integral_smul c f.val }
  obtain ⟨n, x, a, he⟩ := exists_sum_eq_of_separating e hsep L
  refine ⟨n, x, a, fun f hf => ⟨hi f hf, ?_⟩⟩
  change L ⟨f, hf⟩ = _
  rw [he, LinearMap.sum_apply]
  rfl

attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
variable (F : Type) [Field F] [NumberField F] (a : ℕ)
local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "N" => (a + 1)
variable {b : ℕ} (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
local notation "fam" => family F N
local notation "J" => blockIndex F N (cuspidalDatumShape d hd)
local notation "P" => StandardParabolicFamily.P (family F N) J
local notation "hK" => isIwasawaCompact_p F N J
local notation "K₀" => standardCompactPoints F N
local notation "dK" => compactHaarProbability F G K₀ (IsIwasawaCompact.isCompact hK)
local notation "M" => StandardParabolicFamily.M (family F N) J
local notation "dM" => normOneRationalQuotientHaarMeasure F M
local notation "res" => StandardParabolicFamily.normOneInducedRestriction (family F N) J (K := K₀)
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance : Mono (CommGroupScheme.groupHom ((fam).f J)).hom.hom.left :=
  ((fam).rootPresentation J).mono_groupHom_f

namespace DatumGramContour
variable {F a d hd} (C : DatumGramContour F a d hd)

/-- The unaveraged intertwining operator on the original datum section,
evaluated at an adelic point and with independent block parameters. -/
def pointIntertwiner (φ : AdelicGL F N → ℂ) (i : Fin C.l) (p : AdelicGroupPoints F G)
    (s : Fin b → ℂ) : ℂ :=
  (hK).intertwiningOperator hK ((fam).iU J) ((fam).l J) ((fam).iU J)
    (C.c i) (C.ret i) (C.w i).val (φ ∘ adelicHomeomorph F N)
    (datumBlockParameter F (cuspidalDatumShape d hd) s) p

set_option maxHeartbeats 6800000 in
/-- The same adelic points and scalars compute the pairing on every
sufficiently separated singleton plane. -/
theorem exists_initialPlaneCoefficient_sum [CompactSpace (AdeleQuotient F)]
    {S : ∀ j, CuspidalOperatorRealization F (d j)} {φ : AdelicGL F N → ℂ}
    (hS : ∀ j, IsTrivialOnSplitCentre (S j)) (hφ : IsCuspidalDatumSection d hd S φ)
    (hb : 0 < b) (i : Fin C.l) :
    ∃ (n : ℕ) (p : Fin n → AdelicGroupPoints F G) (c : Fin n → ℂ) (A : ℝ),
      ∀ u : DatumCentreSpace d, (∀ j k, j < k → A < u.val j - u.val k) → ∀ v,
        C.initialPlaneCoefficient φ u i v = ∑ j, c j * C.pointIntertwiner φ i (p j)
          ((datumSingletonChart d hb).planeParameter u v) := by
  let rho := MatrixRepresentation.standard (Fin N) (CommRingCat.of F)
  have hρ : IsClosedSubgroup rho := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  let hs := (isConnectedReductive_generalLinear F (Fin N)).smoothDimension_spec
  let hcalc := adelicDifferentialCommutator_of_smooth F G hs
  let test := φ ∘ adelicHomeomorph F N
  have htest := hφ.isSquareIntegrableInducedForm_family (Nat.succ_pos a) hS hs hcalc
  have ht := (fam).memLp_normOneInducedRestriction J (hK).isCompact rho hs hcalc htest
  have hA := ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
  have hT := (fam).maximalSplit.isSplitSubtorus.1
  obtain ⟨m, ψ, q, _, hψ, _, _, R, hexp⟩ :=
    MainTermFamily.intertwiningSquareIntegrableExpansion F G P M ((fam).U J) P M ((fam).U J)
      ((fam).A J) ((fam).A J) ((fam).p J) ((fam).iU J) ((fam).l J) ((fam).a J)
      ((fam).rootPresentation J) hA hT ((fam).p J) ((fam).iU J) ((fam).l J) ((fam).a J)
      ((fam).rootPresentation J) (C.ret i) (C.w i).val (C.c i) (fam).connectedReductive
      ((fam).isUnipotentRadical J) ((fam).isUnipotentRadical J)
      ((fam).isIso_subgroupMultiplication_levi_radical J) (C.retract i)
      (C.conjugation i) K₀ hK hK rho hs hcalc test (standardCompactPoints_isMaximalCompact F N) hρ htest
  let ν := (dK).prod dM
  let v (j : Fin m) := fun z => (res) (ψ j) z * conj ((res) test z)
  have hv (j) : Integrable (v j) ν :=
    ((fam).memLp_normOneInducedRestriction J (hK).isCompact rho hs hcalc (hψ j)).integrable_mul ht.star
  obtain ⟨n, y, c, hy⟩ := exists_integral_eq_finite_evaluation hv
  let pt (z : K₀ × NormOneRationalQuotient F M) := AdelicGroupPoints.map F P G ((fam).p J)
    (AdelicGroupPoints.map F M P ((fam).l J) z.2.out.val) * z.1.val
  obtain ⟨A, hgap⟩ := C.exists_gap_regularAt R
  refine ⟨n, fun j => pt (y j), fun j => (C.scale : ℂ) * (c j * conj ((res) test (y j))), A,
    fun u hu v' => ?_⟩
  obtain ⟨x, rfl⟩ := (datumSingletonEquiv d).surjective v'
  let lam := C.point (C.centreEquiv.symm u) (C.imaginaryEquiv.symm x)
  have hreg : ((fam).rootPresentation J).IsRegularParameter hA hT R lam :=
    (EisensteinLine.isRegularParameter_add_imaginaryParameter ((fam).rootPresentation J)
    hA hT _ _).mpr (hgap u hu)
  let op := (hK).intertwiningOperator hK ((fam).iU J) ((fam).l J) ((fam).iU J)
    (C.c i) (C.ret i) (C.w i).val test lam
  let w := fun z => op (pt z) * conj ((res) test z)
  have hw : w ∈ Submodule.span ℂ (Set.range v) := by
    have he : w = ∑ j, q j lam • v j := by
      funext z
      change op (pt z) * _ = _
      rw [show op (pt z) = _ from hexp lam hreg (pt z), Finset.sum_mul, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    rw [he]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨hi, he⟩ := hy w hw
  let : IsFiniteMeasure dM := connectedReductiveFiniteVolume F M
    ((fam).isCompatible J).levi.isConnectedReductive
  have hav : C.initialPlaneCoefficient φ u i ((datumSingletonEquiv d) x) =
      (C.scale : ℂ) * ∫ z, w z ∂ν := by
    rw [initialPlaneCoefficient, LinearEquiv.symm_apply_apply, initialLeviAverage]
    refine congrArg ((C.scale : ℂ) * ·) (Eq.symm ((integral_prod _ hi).trans ?_))
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    unfold leviFactor inducingLeviPairingAt leviPairing
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [leviPairingIntegrand, map_comp_apply_of_hom]
    rfl
  rw [hav, he, Finset.mul_sum, datumSingletonChart_parameter]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold pointIntertwiner
  rw [← C.point_centrePoint]
  change (C.scale : ℂ) * (c j * (op (pt (y j)) * conj ((res) test (y j)))) = _
  rw [mul_comm (op (pt (y j))), ← mul_assoc (c j), ← mul_assoc]

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
