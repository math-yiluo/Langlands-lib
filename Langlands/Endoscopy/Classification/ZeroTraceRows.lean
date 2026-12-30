import Langlands.Endoscopy.Classification.PrincipalOrbitTwist
import Langlands.Endoscopy.Classification.PrincipalPoint
import Langlands.Endoscopy.Classification.DiscreteSamples

/-! # Principal comparison at the zero representative from orbital rows -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
open HarmonicAnalysis Packet PrincipalCuts SimultaneousTransfer CoTempered CoTempered.OrderedResidual
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2100000
universe u v w i g r o a b c d l m
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (Y : D.OrderedCuts x 0)

/-- The GL comparison and the two stable orbital identities at zero.
Each ambient row uses one linear form on the ordered regular parameters. -/
structure ZeroTraceRows where
  twist : (D.gl x).TwistTransport.{u,v,w,i,g,r,o,a,l} (D.gl (D.choice x 0).pos.key)
    (D.choice x 0).pos.factor.eta (B.P x).blocks
  point : (D.gl (D.choice x 0).neg.key).PointChart.{u,v,w,i,g,r,o,a,m}
  rows : D.PrincipalRows x
  pos : D.PrincipalRows (D.choice x 0).pos.key
  neg : D.PrincipalRows (D.choice x 0).neg.key
  ambient : D.PresentsRows x rows
  left : D.PresentsRows (D.choice x 0).pos.key pos
  right : D.PresentsRows (D.choice x 0).neg.key neg
  partner : rows → pos
  ratio : rows → ℂˣ
  orbits : ∀ R : rows, twist.RowTwist R.val (partner R).val (ratio R)
  unitRow : neg
  unitTest : SchwartzBruhat (D.gl (D.choice x 0).neg.key).glGroup.X
  unitValue : unitRow.val.glForm unitTest = 1
  project : rows → (Y.groupOrbits.Regular → ℂ) →ₗ[ℂ] ℂ
  source : ∀ (R : rows) (t : B.S.ConnectedTest (B.P x).group),
    project R (Y.sourceVector t.val) = R.val.stableForm (restrict (B.group x) t.val)
  target : ∀ (R : rows) (h : (D.E x 0).Tests), project R (Y.targetVector h) =
    ((ratio R : ℂ) * (partner R).val.stableForm
      (restrict (B.group (D.choice x 0).pos.key) (OrderedCuts.left h))) *
    (unitTest 1 * unitRow.val.stableForm
      (restrict (B.group (D.choice x 0).neg.key) (OrderedCuts.right h)))

namespace ZeroTraceRows
variable {Y} (C : ZeroTraceRows.{u,v,w,i,g,r,o,a,l,m} Y)

private theorem point_eval (f : SchwartzBruhat (D.gl (D.choice x 0).neg.key).glGroup.X) :
    C.unitTest 1 * C.unitRow.val.glForm f = f 1 := by
  let _ := C.point.singleton (D.negative_degree_zero x)
  have he : C.unitTest 1 • f = f 1 • C.unitTest := by
    apply Hecke.TestFunction.ext
    intro z
    rw [Subsingleton.elim z 1]
    exact mul_comm _ _
  have ht := congrArg C.unitRow.val.glForm he
  simpa only [map_smul, smul_eq_mul, C.unitValue, mul_one] using ht

/-- Each tensor gives one transported GL test. The negative test
contributes its scalar value at the identity. -/
def collapse {f : B.S.Test (B.P x).group} (p : Y.GLSum f) : SchwartzBruhat (D.gl x).glGroup.X :=
  ∑ j, p.neg j 1 • C.twist.send (p.pos j)

theorem collapse_character {f : B.S.Test (B.P x).group} (p : Y.GLSum f) :
    (D.gl x).character (C.collapse p) = p.trace := by
  rw [collapse, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change _ = (D.gl (D.choice x 0).pos.key).character (p.pos j) *
    (D.gl (D.choice x 0).neg.key).character (p.neg j)
  rw [map_smul, smul_eq_mul, C.twist.character_eq, C.point.character_eq (D.negative_degree_zero x),
    mul_comm]

theorem collapse_row {f : B.S.Test (B.P x).group} (p : Y.GLSum f) (R : C.rows) :
    R.val.glForm (C.collapse p) = C.project R (Y.sourceVector f) := by
  rw [collapse, map_sum, p.vector, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hp := (C.left _ _).mp (p.left j) (C.partner R).val (C.partner R).property
  have hn := (C.right _ _).mp (p.right j) C.unitRow.val C.unitRow.property
  have hpos := (Row.matches_iff _ _ _).mp hp
  have hneg := (Row.matches_iff _ _ _).mp hn
  rw [map_smul, smul_eq_mul, (C.orbits R).glForm, C.target]
  unfold OrderedCuts.left OrderedCuts.right
  rw [← hpos, ← hneg, C.point_eval, mul_comm]

include C in
/-- Only the ambient principal transfer kernel is used to compare the
extended traces. No character identity on the ordered factors is required. -/
theorem zeroTrace (hk : D.PrincipalKernel x) (g : SchwartzBruhat (D.gl x).glGroup.X) (t)
    (h : (D.L x).matching (D.L x).principal g t) (p : Y.GLSum t.val) :
    (D.L x).extendedTheta g = p.trace := by
  change (D.gl x).character g = p.trace
  rw [← C.collapse_character p, ← sub_eq_zero, ← map_sub]
  apply C.ambient.kernel_iff.mp hk
  intro R
  rw [map_sub, C.collapse_row, C.source]
  exact sub_eq_zero.mpr ((Row.matches_iff _ _ _).mp (C.ambient g t |>.mp h R.val R.property))

end ZeroTraceRows

section Component
open MeasureTheory ActionOrbital
attribute [local instance high] LocalGroup.conjugation

/-- Direct support argument on the ordered orbital integrals, independent of
the existence of a packet comparison at this key. -/
theorem OrderedCuts.source_opposite {s : A (B.P x).I} {Z : D.OrderedCuts x s}
    (geo : Geometry Z) (he : B.C.kind (B.P x).group = .evenO)
    (f : B.S.Test (B.P x).group) (hf : B.S.OnComponent ((B.P x).family.det s + 1) f) :
    Z.sourceVector f = 0 := by
  funext δ
  let G := B.group x
  let R := Z.groupOrbits.source δ
  unfold OrderedCuts.sourceVector source LocalGroup.orbital Tempered.OrbitRow.value
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_right _ ?_
  let _ := (R.term j).space
  change (∫ q, orbitFunction G.identity.toSubgroup (R.term j).x f.val q ∂(R.term j).ν) = 0
  apply integral_eq_zero_of_ae
  refine Filter.Eventually.of_forall fun q ↦ ?_
  obtain ⟨y,rfl⟩ := Quotient.exists_rep q
  apply hf (y⁻¹ • (R.term j).x)
  have hy : (y⁻¹ • (R.term j).x) ∈ G.identity ↔ (R.term j).x ∈ G.identity := by
    change y.val⁻¹ * (R.term j).x * (y.val⁻¹)⁻¹ ∈ G.identity ↔ _
    constructor
    · intro h
      have a := G.identity.mul_mem (G.identity.mul_mem y.property h) (G.identity.inv_mem y.property)
      simpa [mul_assoc] using a
    · exact fun h ↦ G.identity.mul_mem (G.identity.mul_mem (G.identity.inv_mem y.property) h)
        (G.identity.inv_mem (G.identity.inv_mem y.property))
  have hcomp : B.S.component (B.P x).group (y⁻¹ • (R.term j).x) =
      (B.P x).family.det s := (if_congr hy rfl rfl).trans (geo.points he δ j)
  rw [hcomp]
  simp

private theorem central (good : B.DistinctGood x) (he : B.C.kind (B.P x).group = .evenO) :
    (B.P x).family.det (z _) = 0 := by
  have e : (B.P x).family.det (z _) = (x.G.degree : ZMod 2) := by
    rw [← B.degree, ECR.Parameter.blocks, ECR.Catalog.expand, good.1]
    simp [ECR.Catalog.dimension, GoodFamily.det, dimParity, ECR.Parameter.family, z]
  rw [e]
  rw [B.kind, B.group_eq] at he
  generalize x.G = G at he ⊢
  cases G <;> simp_all only [Index.kind, Index.degree, Nat.cast_mul, Nat.cast_ofNat,
    CharTwo.two_eq_zero, zero_mul, reduceCtorEq]

end Component

/-- Construct the samples from the principal and ordered geometries. -/
def samplesOfRows (good : B.DistinctGood x)
    (cuts : ∀ s, D.OrderedCuts x s) (geo : ∀ s, Geometry (cuts s))
    (ker : ∀ s, (cuts s).KernelRows)
    (gen : ∀ s, ∃ A : ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} D x s, A.Generated)
    (zero : ZeroTraceRows.{u,v,w,i,g,r,o,a,l,m} (cuts 0)) (hk : D.PrincipalKernel x)
    (exchange : ∀ s, representative B x ((B.P x).family.centralRelations.mkQ s) ≠ s →
      D.Exchanges x s (s + z _)) :
    D.DiscreteSamples.{u,v,w,i,g,r,o,a,b,c,d} x where
  cuts := cuts
  geo := geo
  ker := ker
  span := gen
  opposite he s := OrderedCuts.source_opposite (geo s) he
  parity := central good
  zeroTrace := zero.zeroTrace hk
  exchange := exchange

end Langlands.Endoscopy.Classification.PacketTable.Transfers
