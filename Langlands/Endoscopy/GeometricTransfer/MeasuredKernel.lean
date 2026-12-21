import Langlands.Endoscopy.GeometricTransfer.MeasuredTransfer

/-! # The supported transfer and its kernel with dual measure lines -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped TensorProduct CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.GeometricParameters

open GeometricTransfer HaarLine Langlands.GroupScheme
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

universe u w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}
    {T : Type z} [TopologicalSpace T] (P : Z.GeometricParameters T)
    (laws : DescentLaws.{u})

abbrev MeasuredFamily (S : Set T) :=
  ∀ e : (Z.diagram laws).E, ((P.cuts laws).stable ((Z.diagram laws).top e)).supported S
    ⊗[ℂ] DualMes (rationalPoints (Z.upper e).H)

def familyCoord (S : Set T) : P.MeasuredFamily laws S ≃ₗ[ℂ] (P.cuts laws).Family S :=
  LinearEquiv.piCongrRight fun e => distCoord (Z.upper e).S.dg _

/-- The group carrying the Haar measure is the group below the auxiliary chart. -/
def equationTarget : (Z.diagram laws).Equation → StableSpace F
  | .irrelevant e r => Z.auxiliary e r
  | .fixedPart i _ => Z.Y i
  | .common i _ _ => Z.Y i

variable [Fintype (Z.diagram laws).E] {S : Set T}

def measuredPack (S : Set T) :
    P.MeasuredFamily laws S →ₗ[ℂ] Module.Dual ℂ (Z.diagram laws).Elliptic :=
  ((P.cuts laws).pack S).comp (P.familyCoord laws S).toLinearMap

theorem measuredPack_injective : Function.Injective (P.measuredPack laws S) :=
  (P.cuts laws).pack_injective.comp (P.familyCoord laws S).injective

variable [ZeroDimensionalSpace T] [T2Space T]
    {L : (Z.diagram laws).source.Q →ₗ[ℂ] (Z.diagram laws).Elliptic}
    (hL : (Z.diagram laws).Transfers (Z.rows laws) L)

/-- Sum on a prescribed set of parameter fibers with dual measures. -/
def supportedTransfer (hS : S.Finite) :
    P.MeasuredFamily laws S →ₗ[ℂ]
      (sourceTests Z.X.d P.source).supported S ⊗[ℂ] DualMes (rationalPoints Z.X.G) :=
  (distCoord Z.X.D.dg _).symm.toLinearMap.comp
    (((P.cuts laws).transferGeom _ L (P.respects laws hL) hS).comp
      (P.familyCoord laws S).toLinearMap)

theorem supportedTransfer_coord (hS : S.Finite) (d : P.MeasuredFamily laws S) :
    distCoord Z.X.D.dg _ (P.supportedTransfer laws hL hS d) =
      (P.cuts laws).transferGeom _ L (P.respects laws hL) hS (P.familyCoord laws S d) :=
  (distCoord Z.X.D.dg _).apply_symm_apply _

theorem supportedTransfer_pairing (hS : S.Finite) (d : P.MeasuredFamily laws S)
    (x : Z.X.tests.Q ⊗[ℂ] Mes (rationalPoints Z.X.G)) :
    pairing Z.X.D.dg ((sourceTests Z.X.d P.source).supported S).subtype
      (P.supportedTransfer laws hL hS d) x =
      ∑ e : (Z.diagram laws).E, pairing (Z.upper e).S.dg
        (((P.cuts laws).stable ((Z.diagram laws).top e)).supported S).subtype
        (d e) (measuredTests laws L e x) := by
  change (distCoord Z.X.D.dg _ (P.supportedTransfer laws hL hS d)).val (testCoord Z.X.D.dg _ x) = _
  erw [P.supportedTransfer_coord, (P.cuts laws).transferGeom_apply _ L (P.respects laws hL) hS]
  change (P.cuts laws).pack S (P.familyCoord laws S d) (L (testCoord Z.X.D.dg _ x)) = _
  rw [Diagram.Cuts.pack_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  change (P.familyCoord laws S d e).val (L (testCoord Z.X.D.dg _ x) e) =
    (P.familyCoord laws S d e).val (testCoord (Z.upper e).S.dg _ (measuredTests laws L e x))
  erw [measuredTests, withMes_coord]
  rfl

theorem supportedTransfer_surjective (hS : S.Finite) (inj : Function.Injective L) :
    Function.Surjective (P.supportedTransfer laws hL hS) := by
  intro d
  obtain ⟨a, ha⟩ := (P.cuts laws).transferGeom_surjective _ L (P.respects laws hL) hS inj
    (distCoord Z.X.D.dg _ d)
  refine ⟨(P.familyCoord laws S).symm a, (distCoord Z.X.D.dg _).injective ?_⟩
  rw [P.supportedTransfer_coord, LinearEquiv.apply_symm_apply, ha]
  rfl

variable [∀ i, Finite ((Z.diagram laws).aut i)]

/-- Induction for an irrelevant Levi, induction after projection to noninvariants,
or the difference of two inductions after projection to invariants. -/
def relationMap (hS : S.Finite) (k : (Z.diagram laws).Equation) :
    ((P.cuts laws).equationCuts k).supported S ⊗[ℂ]
      DualMes (rationalPoints (equationTarget laws k).H) →ₗ[ℂ] P.MeasuredFamily laws S :=
  (P.familyCoord laws S).symm.toLinearMap.comp
    (((P.cuts laws).familyEquiv hS).symm.toLinearMap.comp
      ((((Z.diagram laws).equationMap k).dualMap.restrict
        (p := ((P.cuts laws).equationCuts k).supported S)
        (q := ((P.cuts laws).ellAway S).dualAnnihilator) (by
          intro d hd
          rw [ClopenTests.supported_eq_annihilator _ hS, Submodule.mem_dualAnnihilator] at hd
          rw [Submodule.mem_dualAnnihilator]
          exact fun _ hy => hd _ ((P.cuts laws).away_le_equation hS k hy))).comp
            (distCoord (equationTarget laws k).S.dg _).toLinearMap))

theorem measuredPack_relation (hS : S.Finite) (k : (Z.diagram laws).Equation)
    (d : ((P.cuts laws).equationCuts k).supported S ⊗[ℂ]
      DualMes (rationalPoints (equationTarget laws k).H)) :
    P.measuredPack laws S (P.relationMap laws hS k d) =
      ((Z.diagram laws).equationMap k).dualMap (distCoord (equationTarget laws k).S.dg _ d).val := by
  rw [measuredPack, relationMap, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    ← Diagram.Cuts.familyEquiv_apply _ hS, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

theorem map_relation_range (hS : S.Finite) (k : (Z.diagram laws).Equation) :
    (LinearMap.range (P.relationMap laws hS k)).map (P.measuredPack laws S) =
      (((P.cuts laws).equationCuts k).supported S).map ((Z.diagram laws).equationMap k).dualMap := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
    exact ⟨_, (distCoord (equationTarget laws k).S.dg _ d).property,
      (P.measuredPack_relation laws hS k d).symm⟩
  · rintro _ ⟨d, hd, rfl⟩
    obtain ⟨x, hx⟩ := (distCoord (equationTarget laws k).S.dg
      (((P.cuts laws).equationCuts k).supported S)).surjective ⟨d, hd⟩
    refine ⟨_, ⟨x, rfl⟩, ?_⟩
    rw [P.measuredPack_relation, hx]

theorem supportedTransfer_kernel [Finite (Z.diagram laws).Equation] (hS : S.Finite)
    (image : LinearMap.range L = (Z.diagram laws).projected) :
    LinearMap.ker (P.supportedTransfer laws hL hS) =
      ⨆ k, LinearMap.range (P.relationMap laws hS k) := by
  apply Submodule.map_injective_of_injective (P.measuredPack_injective laws)
  rw [Submodule.map_iSup]
  have e : (LinearMap.ker (P.supportedTransfer laws hL hS)).map
      (P.familyCoord laws S).toLinearMap =
      LinearMap.ker ((P.cuts laws).transferGeom _ L (P.respects laws hL) hS) := by
    apply le_antisymm
    · rintro _ ⟨d, hd, rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [LinearEquiv.coe_coe, ← P.supportedTransfer_coord laws hL hS,
        LinearMap.mem_ker.mp hd, map_zero]
      rfl
    · intro a ha
      refine ⟨(P.familyCoord laws S).symm a, LinearMap.mem_ker.mpr ?_,
        (P.familyCoord laws S).apply_symm_apply _⟩
      apply (distCoord Z.X.D.dg _).injective
      rw [P.supportedTransfer_coord, LinearEquiv.apply_symm_apply, LinearMap.mem_ker.mp ha, map_zero]
      rfl
  nth_rw 1 [measuredPack]
  erw [Submodule.map_comp, e, (P.cuts laws).transferGeom_kernel _ L (P.respects laws hL)
    hS (Z.covers laws) image, Diagram.relations_eq_iSup]
  apply iSup_congr
  intro k
  rw [P.map_relation_range laws hS, ← Diagram.Cuts.equation_supported _ hS,
    ClopenTests.supported_eq_annihilator _ hS]

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.GeometricParameters
