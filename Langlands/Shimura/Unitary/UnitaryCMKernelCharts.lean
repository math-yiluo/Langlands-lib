import Langlands.Shimura.Unitary.UnitaryKernelStableMatching
import Langlands.Shimura.Unitary.UnitaryCMChartComparisonProof

/-! # Explicit isomorphisms to the product multiplier kernels -/

noncomputable section

set_option maxRecDepth 8000
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000

open NumberField Topology
open Langlands.BaseChange.Unitary Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.UnitaryFundamentalLemma
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {p n : ℕ} [Fact p.Prime] [NeZero n] {D : CentralSimpleUnitaryData E K A n}

attribute [local instance] cmCharZero cmValRel cmLocal

local notation "V" => FinitePlacesAbove E (rationalPrimePlace p)
open Langlands.TraceFormula RelativeProduct
open CentralSimpleUnitaryData (unitaryLevel)

variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
  (hp : IsUnramifiedAt (rationalPrimePlace p) K)

abbrev cmRelative : UnitaryCMRelativeData E p n := fun v => (cmCoordinates v c hp).datum

local notation "R" => cmRelative c hp
local notation "Q" => fun v : V => cmCoordinates v c hp

/-- The linear chart regrouped by places of the totally real field. -/
def cmMatrix : LinearPoints K n p ≃ₜ* (∀ v : V, (cmFibre v c hp).H) :=
  (chartDatumLinearEquiv c hp).symm.trans (cmSplitH c hp)

/-- The ordinary chart with simultaneous multiplier one. -/
def cmOrdinary : UnitaryPoints p D ≃ₜ* J₀ (R) :=
  ((chartDatumUnitaryEquiv c hp).trans (cmSplitG c hp)).trans
    ((piContinuousMulEquiv (fun v => ((R) v).base.kernelEquivUnitary.symm)).trans
      (piSubgroupEquiv (fun v => ((R) v).base.multiplier.ker) (J₀ (R)) fun x => by
        change ν₀ (R) x = 1 ↔ _
        exact funext_iff).symm)

/-- The linear chart with simultaneous multiplier one in the extended groups. -/
def cmLinear : LinearPoints K n p ≃ₜ* Jₑ (R) :=
  (cmMatrix c hp).trans
    ((piContinuousMulEquiv (fun v => ((Q) v).linearEquiv.symm)).trans
      (piSubgroupEquiv (fun v => ((R) v).upper.multiplier.ker) (Jₑ (R)) fun x => by
        change νₑ (R) x = 1 ↔ _
        exact funext_iff).symm)

def cmBasePoint (x : UnitaryPoints p D) (v : V) : ((R) v).base.multiplier.ker :=
  ⟨(cmOrdinary c hp x).val v, congrFun (show ν₀ (R) (cmOrdinary c hp x).val = 1 from
    (cmOrdinary c hp x).property) v⟩

def cmUpperPoint (x : LinearPoints K n p) (v : V) : ((R) v).upper.multiplier.ker :=
  ⟨(cmLinear c hp x).val v, congrFun (show νₑ (R) (cmLinear c hp x).val = 1 from
    (cmLinear c hp x).property) v⟩

omit [NeZero n] in
theorem cmOrdinary_matrix (x : UnitaryPoints p D) (v : V) :
    ((R) v).base.matrixUnit ((cmOrdinary c hp x).val v) = cmMatrix c hp (chartUnit c x) v := rfl

omit [NeZero n] in
theorem cmLinear_matrix (x : LinearPoints K n p) (v : V) :
    ((Q) v).linearEquiv (cmUpperPoint c hp x v) = cmMatrix c hp x v :=
  ((Q) v).linearEquiv.apply_symm_apply _

theorem cmOrdinary_level (x : UnitaryPoints p D) :
    x ∈ unitaryLevel c ↔ (cmOrdinary c hp x).val ∈ K₀ (R) := by
  rw [chartDatumUnitaryEquiv_mem_KG c hp]
  refine (cmSplitH_mem c hp (chartDatumUnitaryEquiv c hp x).val).trans ?_
  rw [K₀, Subgroup.mem_pi]
  simp only [Set.mem_univ, true_implies]
  rfl

theorem cmLinear_level (x : LinearPoints K n p) :
    x ∈ linearLevel K n p ↔ (cmLinear c hp x).val ∈ Kₑ (R) := by
  let l := chartDatumLinearEquiv c hp
  refine (chartDatumLinearEquiv_mem_KH c hp (l.symm x)).symm.trans ?_
  refine (cmSplitH_mem c hp _).trans ?_
  rw [Kₑ, Subgroup.mem_pi]
  simp only [Set.mem_univ, true_implies]
  refine forall_congr' fun v => ?_
  change cmMatrix c hp x v ∈ (cmFibre v c hp).KH.subgroup ↔ _
  rw [← cmLinear_matrix]
  exact ((Q) v).linearEquiv_mem_KH (cmUpperPoint c hp x v)

theorem cmLinear_twist (x : LinearPoints K n p) :
    cmLinear c hp (chartTwist c x) = kernelAction (R) (cmLinear c hp x) := by
  apply Subtype.ext
  funext v
  let y := cmUpperPoint c hp x v
  let z := unitaryUpperAction (R) v y
  suffices cmUpperPoint c hp (chartTwist c x) v = z from congrArg Subtype.val this
  apply ((Q) v).linearEquiv.injective
  rw [cmLinear_matrix, ((Q) v).linearEquiv_action y z rfl]
  unfold y
  rw [cmLinear_matrix]
  let l := chartDatumLinearEquiv c hp
  have h : l.symm (chartTwist c x) = (chartUnitaryDatum c hp).twist (l.symm x) :=
    l.injective ((l.apply_symm_apply _).trans (chartDatumLinearEquiv_twist c hp (l.symm x)).symm)
  exact (congrArg (fun y => cmSplitH c hp y v) h).trans (cmSplitH_twist c hp _ v)

omit [NeZero n] in
theorem cmOrdinary_regular (z : UnitaryPoints p D) (hz : IsUnitaryRegularSemisimple c z) :
    ∀ v, ((R) v).base.IsRegularSemisimple ((cmOrdinary c hp z).val v) :=
  (cmSplitH_regular c hp _).mp ((chartDatumUnitaryEquiv_regular_iff c hp z).mp hz)

omit [NeZero n] in
theorem cmOrdinary_fibre (z : UnitaryPoints p D) (hz : IsUnitaryRegularSemisimple c z)
    (x : UnitaryPoints p D) : IsUnitaryStablyConjugate z x ↔
      (cmOrdinary c hp x).val ∈ ordinaryFibre (R) (cmOrdinary c hp z).val := by
  refine (isUnitaryStablyConjugate_iff_datumConjugate c hz hp _).trans ?_
  refine (cmSplitH_conj c hp _ _).trans (forall_congr' fun v => ?_)
  have he (y) : ((R) v).base.multiplier ((cmOrdinary c hp y).val v) = 1 :=
    (cmBasePoint c hp y v).property
  exact (and_iff_right ((he z).trans (he x).symm)).symm

theorem cmLinear_fibre (z : UnitaryPoints p D) (hz : IsUnitaryRegularSemisimple c z)
    (x : LinearPoints K n p) : IsUnitaryNormOf c z x ↔
      (cmLinear c hp x).val ∈ twistedFibre (R) (cmOrdinary c hp z).val := by
  refine (isUnitaryNormOf_iff_datumConjugate c hz hp _).trans ?_
  refine (cmSplitH_conj c hp _ _).trans (forall_congr' fun v => ?_)
  refine Iff.trans ?_ (((Q) v).isNormOf_iff (cmBasePoint c hp z v) (cmUpperPoint c hp x v)).symm
  rw [cmLinear_matrix, cmSplitH_norm]
  rfl

open MeasureTheory

private theorem first_conj {L : Type} [Field L] [CharZero L] [TopologicalSpace L]
    [ValuativeRel L] [IsNonarchimedeanLocalField L] (B : QuadraticUnitaryCoordinates L n)
    (x : B.base.multiplier.ker) (y : B.upper.multiplier.ker) (h : B.upper.H)
    (hh : MulAut.conj h (B.upper.matrixUnit (B.datum.baseChange x.val)) =
      B.upper.matrixUnit (B.datum.norm y.val)) :
    MulAut.conj (B.pair h).1 (B.base.matrixUnit x.val) = B.U.norm (B.linearEquiv y) := by
  have he := congrArg B.pair hh
  rw [B.datum.baseChange_matrixUnit, MulAut.conj_apply, map_mul, map_mul, map_inv,
    B.pair_ambientExtend, B.pair_norm] at he
  exact congrArg Prod.fst he

private theorem lift_first_conj {L : Type} [Field L] [CharZero L] [TopologicalSpace L]
    [ValuativeRel L] [IsNonarchimedeanLocalField L] (B : QuadraticUnitaryCoordinates L n)
    (x t : B.base.multiplier.ker) (y w : B.upper.multiplier.ker)
    (hx : B.base.IsRegularSemisimple x.val) (ht : t.val ∈ B.base.centralizer x.val)
    (h : B.upper.H) (hh : MulAut.conj h (B.upper.matrixUnit (B.datum.baseChange x.val)) =
      B.upper.matrixUnit (B.datum.norm y.val))
    (hw : B.linearEquiv w = MulAut.conj (B.pair h).1 (B.base.matrixUnit t.val)) :
    B.upper.matrixUnit w.val = MulAut.conj h (B.datum.ambientExtend (B.base.matrixUnit t.val)) := by
  have hν : B.base.multiplier x.val = B.datum.scalarNorm (B.upper.multiplier y.val) := by
    rw [show B.upper.multiplier y.val = 1 from y.property, map_one]
    exact x.property
  let e := B.datum.twistedCentralizerConj hx h hh hν
  let u := e ⟨t.val, ht⟩
  have hu : B.upper.multiplier u.val = 1 := by
    change Units.map (algebraMap L B.datum.extension.L).toMonoidHom (B.base.multiplier t.val) = 1
    rw [show B.base.multiplier t.val = 1 from t.property, map_one]
  let u' : B.upper.multiplier.ker := ⟨u.val,hu⟩
  have he : B.upper.matrixUnit u'.val = MulAut.conj h (B.datum.ambientExtend (B.base.matrixUnit t.val)) := rfl
  rw [← he]
  apply congrArg (fun y : B.upper.multiplier.ker => B.upper.matrixUnit y.val)
  apply B.linearEquiv.injective
  rw [hw]
  change _ = (B.pair (B.upper.matrixUnit u'.val)).1
  rw [he, MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv, B.pair_ambientExtend]
  rfl


/-- The tangent volume provides the same reference normalization on both product charts. -/
theorem cmTransport (z : UnitaryPoints p D) (hz : IsUnitaryRegularSemisimple c z)
    (vol : UnitaryTangentVolume z) :
    ∃ m : Measure (UnitaryCentralizer z), m.IsHaarMeasure ∧
      (∀ x, IsUnitaryStablyConjugate z x → ∀ a, vol.AssociatedUnitaryHaar x a →
        OrdinaryTransport (cmOrdinary c hp) z m x a) ∧
      ∀ y, IsUnitaryNormOf c z y → ∀ b, vol.AssociatedLinearHaar c y b →
        TwistedTransport (cmOrdinary c hp) (cmLinear c hp) z (chartTwist c) m y b := by
  obtain ⟨m, hm, ho, ht⟩ := exists_transportedHaar_of_regular c z hz vol
  refine ⟨m, hm.1, ?_, ?_⟩
  · intro x hx a ha h hh
    let k := (cmMatrix c hp).symm h
    have hk : cmMatrix c hp k = h := (cmMatrix c hp).apply_symm_apply _
    have he : k * chartUnit c z * k⁻¹ = chartUnit c x := by
      apply (cmMatrix c hp).injective
      rw [map_mul, map_mul, map_inv, hk]
      exact funext hh
    obtain ⟨e, he', -, -, hmap⟩ := (ho x hx).2 k he
    refine ⟨e, e.continuous.measurable, hmap a ha, fun t i => ?_⟩
    erw [cmOrdinary_matrix, cmOrdinary_matrix, he', map_mul, map_mul, map_inv, hk]
    rfl
  · intro y hy b hb h hh
    let g := fun v => (((Q) v).pair (h v)).1
    let k := (cmMatrix c hp).symm g
    have hk : cmMatrix c hp k = g := (cmMatrix c hp).apply_symm_apply _
    have he : k * chartUnit c z * k⁻¹ = twistedNorm c y := by
      apply (cmMatrix c hp).injective
      rw [map_mul, map_mul, map_inv, hk]
      funext v
      have he := first_conj ((Q) v) (cmBasePoint c hp z v) (cmUpperPoint c hp y v) (h v) (hh v)
      rw [cmLinear_matrix] at he
      refine he.trans ?_
      let l := chartDatumLinearEquiv c hp
      exact (cmSplitH_norm c hp (l.symm y) v).symm.trans
        (congrArg (fun x => cmSplitH c hp x v) (chartDatumLinearEquiv_norm c hp (l.symm y)))
    obtain ⟨e, he', -, hmap⟩ := (ht y hy).2 k he
    refine ⟨e, e.continuous.measurable, hmap b hb, fun t i => ?_⟩
    have hcomm : t.val * z = z * t.val := by
      have ht' : t.val⁻¹ * z * t.val = z := t.property
      rw [mul_assoc, inv_mul_eq_iff_eq_mul] at ht'
      exact ht'.symm
    have hc : (cmBasePoint c hp t.val i).val ∈ ((R) i).base.centralizer (cmBasePoint c hp z i).val := by
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      have h := congrArg (cmOrdinary c hp) hcomm
      rw [map_mul, map_mul] at h
      exact congrFun (congrArg Subtype.val h) i
    refine lift_first_conj ((Q) i) (cmBasePoint c hp z i) (cmBasePoint c hp t.val i)
      (cmUpperPoint c hp y i) (cmUpperPoint c hp (e t).val i) (cmOrdinary_regular c hp z hz i) hc
      (h i) (hh i) ?_
    rw [cmLinear_matrix, he', map_mul, map_mul, map_inv, hk]
    rfl

end Langlands.Shimura.UnitaryFundamentalLemma
