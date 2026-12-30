import Langlands.Endoscopy.LieGlobal.LieOrbital
import Langlands.Endoscopy.LieGlobal.OrbitCovolumeProof
import Langlands.Endoscopy.LieGlobal.LieThetaProof
import Langlands.Global.RankinSelberg.EqualAnalyticTheta
import Langlands.Global.AdelicNormOneHaarRightInvariantProof
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # Descending the rational Lie orbit integral -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme QuotientIntegration BaseChange
  Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic
  Automorphic.CuspidalWhittaker

universe u

variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
  {n : ℕ} (c : Lie.FiniteCoordinates G n) (X : Additive (lieKernel G k))

local notation "H" => normOneSubgroup k G
local notation "ι" => lieKernelMapLinear G (Algebra.ofId k (Adeles k))

private theorem orbitRowContinuous :
    Continuous fun g : H =>
      (lieRow c (.of k (Adeles k)) (adjoint G (Adeles k) g.val ((ι) X)) : RowVector k n) := by
  have hm : Continuous fun g : H =>
      ratRow k n (lieRow c (.of k k) X) * (adjointRowMatrix c g.val).val :=
    continuous_const.matrix_mul (Units.continuous_val.comp
      ((continuous_adjointRowMatrix c).comp continuous_subtype_val))
  exact hm.congr fun g => (lieRow_adjoint c g.val X).symm

include c in
theorem isClosed_adelicLieStabilizer :
    IsClosed (adelicLieStabilizer X : Set (H)) := by
  let : T2Space (Adeles k) := adeles_t2Space k
  have h := isClosed_eq (X := RowVector k n) (orbitRowContinuous c X)
    (continuous_const (y := (lieRow c (.of k (Adeles k)) ((ι) X) : RowVector k n)))
  convert h using 1
  exact Set.ext fun g => (lieRow c (.of k (Adeles k))).injective.eq_iff.symm

set_option maxHeartbeats 1000000 in
include c in
theorem principalLieStabilizer_eq_inf :
    principalLieStabilizer X = rationalNormOneSubgroup k G ⊓ adelicLieStabilizer X := by
  have hinj : Function.Injective (ι) := by
    intro Y Z h
    apply (c.equiv (.of k k)).injective
    have h' := congrArg (c.equiv (.of k (Adeles k))) h
    have hn := c.naturality (CommAlgCat.ofHom (Algebra.ofId k (Adeles k)))
    have hh := (hn Y).symm.trans (h'.trans (hn Z))
    funext j
    exact algebraMap_adeles_injective k (congrFun hh j)
  have he (a : RationalGroupPoints k G) :
      rationalNormOne k G a ∈ adelicLieStabilizer X ↔ a ∈ rationalLieStabilizer X := by
    change adjoint G (Adeles k) (rationalNormOne k G a).val ((ι) X) = (ι) X ↔
      adjoint G k a X = X
    refine Iff.trans ?_ hinj.eq_iff
    rw [adjoint_naturality]
    exact Iff.rfl
  apply le_antisymm
  · refine le_inf ((rationalLieStabilizer X).map_le_range (rationalNormOne k G)) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact (he a).mpr ha
  · rintro _ ⟨⟨a, rfl⟩, ha⟩
    exact ⟨a, (he a).mp ha, rfl⟩

theorem conjugateValue_mul_stabilizer (f : Additive (lieKernel G (Adeles k)) → ℂ)
    (a : adelicLieStabilizer X) (g : H) :
    conjugateValue (a.val * g).val⁻¹ f X = conjugateValue g.val⁻¹ f X := by
  have ha : adjoint G (Adeles k) a.val.val⁻¹ ((ι) X) = (ι) X := a⁻¹.property
  rw [Subgroup.coe_mul, mul_inv_rev, conjugateValue, map_mul, Module.End.mul_apply, ha]
  rfl

variable [LocallyOfFiniteType G.X.hom]

section

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private theorem measuresOfComm (hG : IsConnectedReductive G)
    (hC : IsClosed (adelicLieStabilizer X : Set (H)))
    (hcomm : ∀ a b : adelicLieStabilizer X, a * b = b * a) :
    Nonempty (LieOrbitalMeasures X) := by
  let C := adelicLieStabilizer X
  let D := (principalLieStabilizer X).subgroupOf C
  have hL : IsDiscrete (principalLieStabilizer X : Set (H)) :=
    (isDiscrete_rationalNormOneSubgroup k G).mono
      ((rationalLieStabilizer X).map_le_range (rationalNormOne k G))
  have hD : IsDiscrete (D : Set C) :=
    hL.preimage continuous_subtype_val.continuousOn Subtype.val_injective
  let : DiscreteTopology D := SetLike.isDiscrete_iff_discreteTopology.mp hD
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let : SecondCountableTopology C := TopologicalSpace.Subtype.secondCountableTopology (C : Set (H))
  let : SecondCountableTopology D := TopologicalSpace.Subtype.secondCountableTopology (D : Set C)
  let : (Measure.haar : Measure (H)).IsMulRightInvariant :=
    normOneHaarRightInvariant k G hG.smooth hG.connectedSpace
  let μC : Measure C := Measure.haar
  let hr : μC.IsMulRightInvariant := ⟨fun x => by
    rw [show (fun y : C => y * x) = fun y => x * y from funext fun y => hcomm y x,
      map_mul_left_eq_self]⟩
  let : (Measure.count : Measure D).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete
      toIsMulLeftInvariant := inferInstance
      open_pos := fun _ _ hU => Measure.count_ne_zero hU }
  obtain ⟨ν, hν⟩ := compatibleMeasureExists C hC Measure.haar μC
  obtain ⟨ρ, hρ⟩ := compatibleMeasureExists D (D.isClosed_of_isDiscrete hD) μC Measure.count
  exact ⟨⟨μC, hr, inferInstance, inferInstance, ν, ρ, hν, hρ⟩⟩

end

set_option maxHeartbeats 1000000 in
theorem lieOrbital : LieOrbitalStatement.{u} := by
  intro k _ _ G _ _ hG n c X
  have hC := isClosed_adelicLieStabilizer c X
  have he := principalLieStabilizer_eq_inf c X
  refine ⟨hC, he, measuresOfComm X hG hC, ?_⟩
  intro M f hf hi
  let U := fun g : normOneSubgroup k G => conjugateValue g.val⁻¹ f X
  have hc : Continuous U := by
    let : CompactSpace (AdeleQuotient k) := compactSpace_adeleQuotient k
    let Ψ := fun y => f ((lieRow c (.of k (Adeles k))).symm y)
    obtain ⟨hcont, _, _⟩ := schwartzBruhat_properties k n (Φ := Ψ) hf
    apply (hcont.comp ((orbitRowContinuous c X).comp continuous_inv)).congr
    exact fun g => congrArg f ((lieRow c (.of k (Adeles k))).symm_apply_apply _)
  let : (Measure.haar : Measure (normOneSubgroup k G)).IsMulRightInvariant :=
    normOneHaarRightInvariant k G hG.smooth hG.connectedSpace
  have hL : IsDiscrete (principalLieStabilizer X : Set (normOneSubgroup k G)) :=
    (isDiscrete_rationalNormOneSubgroup k G).mono (he.le.trans inf_le_left)
  let := LeftCosetSpace.discreteQuotientBorelSpace _ hL
  have hν := LeftCosetSpace.haarQuotientMeasure_isCompatible _ hL
  let := M.rightInvariant
  let := M.finiteOnCompacts
  let : MeasurableSpace (LeftQuotient (adelicLieStabilizer X)) := leftQuotientMeasurableSpace _
  let : BorelSpace (LeftQuotient (adelicLieStabilizer X)) := leftQuotient_borelSpace _
  let : MeasurableSpace (LeftQuotient
    ((principalLieStabilizer X).subgroupOf (adelicLieStabilizer X))) := leftQuotientMeasurableSpace _
  let : BorelSpace (LeftQuotient
    ((principalLieStabilizer X).subgroupOf (adelicLieStabilizer X))) := leftQuotient_borelSpace _
  exact orbitCovolume hL hC (he.le.trans inf_le_right) hν
    M.orbital_compatible M.rational_compatible U hc (conjugateValue_mul_stabilizer X f) hi

end Langlands.Endoscopy.LieGlobal
