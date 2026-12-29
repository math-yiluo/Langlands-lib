import Langlands.Endoscopy.CoTempered.FlagAction

/-! # A common compact test in the maximal radical -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Aubert.General MeasureTheory

universe g r m n
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P L N : Subgroup G} {O : OuterParabolic P L N}
  (R : Reflection O) (K : OpenSubgroup G)

namespace Reflection

/-- The stabilizer in the refined radical is precisely the inner radical. -/
theorem intersection :
    R.fine.N ⊓ movedRadical R.fine.N R.w = L ⊓ R.fine.N := by
  apply le_antisymm _ (le_inf inf_le_right R.positive)
  intro x hx
  have hP : R.fine.N ≤ P := R.fine.split.unipotent_le.trans R.fine.parabolic_le
  let y : R.fine.N := ⟨x,hx.1⟩
  let p := Subgroup.inclusion hP y
  have ht : (O.split.projection p : G) ∈ movedRadical R.fine.N R.w :=
    R.positive ⟨(O.split.projection p).property,
      NestedParabolic.projection_mem O.split hP R.fine.radical y⟩
  have he := Subgroup.disjoint_def.mp R.opposite (O.split.projection_inv_mul_mem p)
    ((movedRadical R.fine.N R.w).mul_mem ((movedRadical R.fine.N R.w).inv_mem ht) hx.2)
  have h : (O.split.projection p : G) = x := inv_mul_eq_one.mp he
  exact ⟨h ▸ (O.split.projection p).property, hx.1⟩

/-- The compact subgroup in target coordinates is stable under the
outer Levi projection restricted to the refined radical. -/
def CompactProjection : Prop :=
  ∀ x : R.fine.N, R.w⁻¹ * (x : G) * R.w ∈ K →
    R.w⁻¹ * (O.split.projection (Subgroup.inclusion
      (R.fine.split.unipotent_le.trans R.fine.parabolic_le) x) : G) * R.w ∈ K

/-- The compact test retains the original side of the Weyl lift. -/
def test : Set N := {u | R.w⁻¹ * (u : G) * R.w ∈ K}

theorem test_of_mem (h : R.w ∈ K) : R.test K = {u : N | (u : G) ∈ K} := by
  ext u
  change R.w⁻¹ * (u : G) * R.w ∈ K ↔ (u : G) ∈ K
  refine ⟨fun hu => ?_, fun hu => K.mul_mem (K.mul_mem (K.inv_mem h) hu) h⟩
  change (u : G) ∈ K.toSubgroup
  simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using
    K.mul_mem (K.mul_mem h hu) (K.inv_mem h)

theorem compactProjection_of_mem (h : R.w ∈ K)
    (hp : ∀ p : P, (p : G) ∈ K → (O.split.projection p : G) ∈ K) :
    R.CompactProjection K := by
  intro x hx
  have hx' : (x : G) ∈ K.toSubgroup := by
    simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using
      K.mul_mem (K.mul_mem h hx) (K.inv_mem h)
  exact K.mul_mem (K.mul_mem (K.inv_mem h) (hp _ hx')) h

theorem test_compact (hK : IsCompact (K : Set G)) : IsCompact (R.test K) := by
  let e := (Homeomorph.mulLeft R.w⁻¹).trans (Homeomorph.mulRight R.w)
  exact O.closedRadical.isClosedEmbedding_subtypeVal.isCompact_preimage
    (e.isCompact_preimage.mpr hK)

theorem test_open : IsOpen (R.test K) :=
  K.isOpen.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)

section
open scoped NNReal ENNReal
variable [MeasurableSpace N] (μ : Measure N)

def mass : ℝ≥0 := (μ (R.test K)).toNNReal

theorem test_mass [IsFiniteMeasureOnCompacts μ] (hK : IsCompact (K : Set G)) :
    μ (R.test K) = R.mass K μ :=
  (ENNReal.coe_toNNReal (R.test_compact K hK).measure_lt_top.ne).symm

theorem mass_ne_zero [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (hK : IsCompact (K : Set G)) :
    R.mass K μ ≠ 0 := by
  have h := (R.test_open K).measure_pos μ ⟨1, by
    change R.w⁻¹ * ((1 : N) : G) * R.w ∈ K
    simp⟩
  rw [R.test_mass K μ hK] at h
  exact ENNReal.coe_ne_zero.mp h.ne'

end

variable {D E : Parabolic G} {w : Lift D E}

private theorem mem_of_test (hw : w.rep = R.w) (hN : N ≤ E.N) (u : N) (h : u ∈ R.test K) :
    Quotient.mk _ (StandardIntegral.back w hN u) ∈ StandardIntegral.orbit w K := by
  refine ⟨StandardIntegral.back w hN u, ?_, rfl⟩
  change w.rep⁻¹ * (u : G) * w.rep ∈ K
  rw [hw]
  exact h

private theorem representative (hw : w.rep = R.w) (hN : N ≤ E.N) (u : N)
    (h : Quotient.mk _ (StandardIntegral.back w hN u) ∈ StandardIntegral.orbit w K) :
    ∃ y : G, y ∈ E.N ∧ R.w⁻¹ * y * R.w ∈ K ∧ y * (u : G)⁻¹ ∈ movedRadical D.N R.w := by
  obtain ⟨x,hx,he⟩ := h
  have hy := (w.transports_pullback.radical x).mp x.property
  have he' : (Quotient.mk _ x : Plancherel.StandardIntertwining.QuotientSpace
      (U := D.N) w.pullback.N) = Quotient.mk _ (StandardIntegral.back w hN u) := he
  have hz : x * (StandardIntegral.back w hN u)⁻¹ ∈ D.N.subgroupOf w.pullback.N :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact he'.symm)
  refine ⟨w.rep * (x : G) * w.rep⁻¹,hy,?_,?_⟩
  · rw [← hw, show w.rep⁻¹ * (w.rep * (x : G) * w.rep⁻¹) * w.rep = (x : G) by group]
    exact hx
  · change R.w⁻¹ * (w.rep * (x : G) * w.rep⁻¹ * (u : G)⁻¹) * (R.w⁻¹)⁻¹ ∈ D.N
    rw [← hw, show w.rep⁻¹ * (w.rep * (x : G) * w.rep⁻¹ * (u : G)⁻¹) * (w.rep⁻¹)⁻¹ =
      (x : G) * (w.rep⁻¹ * (u : G) * w.rep)⁻¹ by group]
    exact hz

theorem maximal_preimage (hw : w.rep = R.w) (hl : D.N = N) (hr : E.N = N) :
    {u : N | Quotient.mk _ (StandardIntegral.back w hr.ge u) ∈ StandardIntegral.orbit w K} =
      R.test K := by
  ext u
  refine ⟨fun h => ?_, R.mem_of_test K hw hr.ge u⟩
  obtain ⟨y,hy,hk,hm⟩ := R.representative K hw hr.ge u h
  have hle : movedRadical D.N R.w ≤ movedRadical R.fine.N R.w :=
    Subgroup.comap_mono (hl.le.trans (NestedParabolic.unipotent_le R.fine.radical))
  have he := Subgroup.disjoint_def.mp R.opposite
    (N.mul_mem (hr.le hy) (N.inv_mem u.property)) (hle hm)
  rw [mul_inv_eq_one.mp he] at hk
  exact hk

theorem refined_preimage (hw : w.rep = R.w) (hl : D.N = R.fine.N) (hr : E.N = R.fine.N)
    (hc : R.CompactProjection K) :
    {u : N | Quotient.mk _ (StandardIntegral.back w
      ((NestedParabolic.unipotent_le R.fine.radical).trans hr.ge) u) ∈ StandardIntegral.orbit w K} =
      R.test K := by
  have hi := NestedParabolic.unipotent_le R.fine.radical
  ext u
  refine ⟨fun h => ?_, R.mem_of_test K hw (hi.trans hr.ge) u⟩
  obtain ⟨y,hy,hk,hm⟩ := R.representative K hw (hi.trans hr.ge) u h
  rw [hl] at hm
  have ht : y * (u : G)⁻¹ ∈ L ⊓ R.fine.N := by
    rw [← R.intersection]
    exact ⟨R.fine.N.mul_mem (hr.le hy) (R.fine.N.inv_mem (hi u.property)),hm⟩
  let x : R.fine.N := ⟨y,hr.le hy⟩
  let p := Subgroup.inclusion (R.fine.split.unipotent_le.trans R.fine.parabolic_le) x
  let z : L := ⟨y * (u : G)⁻¹,ht.1⟩
  have hp : O.split.projection p = z := by
    apply (O.split.projection_eq_iff p z).mpr
    change (y * (u : G)⁻¹)⁻¹ * y ∈ N
    rw [show (y * (u : G)⁻¹)⁻¹ * y = (u : G) by group]
    exact u.property
  have hpk : R.w⁻¹ * (O.split.projection p : G) * R.w ∈ K := hc x hk
  rw [hp] at hpk
  have hmem := K.mul_mem (K.inv_mem hpk) hk
  change (R.w⁻¹ * (y * (u : G)⁻¹) * R.w)⁻¹ * (R.w⁻¹ * y * R.w) ∈ K at hmem
  rw [show (R.w⁻¹ * (y * (u : G)⁻¹) * R.w)⁻¹ * (R.w⁻¹ * y * R.w) =
    R.w⁻¹ * (u : G) * R.w by group] at hmem
  exact hmem

end Reflection
end Langlands.Endoscopy.CoTempered.MainDiagram

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining

universe u
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

universe v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {b : ℕ+} {k N : ℕ}
  {labels : Fin N → Coordinate b k} {s t : Fin N → ℤ}
  {ρ : MatrixRepresentation G (Fin N)}

open BlockOrders
universe w

open Reversal
variable {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
open MeasureTheory

namespace FlagTorus.Frame.Rectangle
variable {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)

universe m n
variable {P L U : Subgroup (rationalPoints G)} {O : OuterParabolic P L U} {R : Reflection O}
variable [LocallyCompactSpace U] [MeasurableSpace U] [BorelSpace U]
  (ν : Measure U) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  {J : H.diagram.upper.Images e} {p : ℂ}
  (T : ChamberCoordinates.{u,v,m,n} J.diagram R p)

/-- The common mass fixes both quotient normalizations. The lower
operator, lift and coefficient identification come from the rectangle. -/
def convergence {α β : ℂ}
    (hM : J.I.D.M = L) (hN : J.I.D.N = U)
    (hl : H.diagram.P₀.D.M = R.fine.M) (hu : H.diagram.P₀.D.N = R.fine.N)
    (hv : H.diagram.wP₀.D.N = R.fine.N)
    (hw : J.w.rep = R.w) (hg : D.g = R.w) (hc : R.CompactProjection C.K)
    (hbase : H.base.mass = R.mass C.K ν)
    (I : StandardIntegral J.w (J.I.twisted p)) (hI : I.OrbitMass C.K H.base.mass)
    (hz : H.diagram.P₀.χ (exponents b e p) ∈ H.diagram.bottom.Ω)
    (hom : ∀ v : π, T.right v = T.left v)
    (hα : ∀ f, (J.maximal p f).1.1 1 = α • (I.weyl f).1.1 1)
    (hβ : H.base.num.val (H.diagram.P₀.χ (exponents b e p)) /
      H.base.den.val (H.diagram.P₀.χ (exponents b e p)) = β) :
    IntegralDiagram.Convergence (Y := H.diagram) (J := J) T ν α β := by
  let : SecondCountableTopology U :=
    (_root_.Topology.IsEmbedding.subtypeVal (p := fun x : rationalPoints G => x ∈ U)).secondCountableTopology
  have hw₀ : H.diagram.bottom.change.w.rep = R.w := hg
  have hm : ν (R.test C.K) = H.base.mass := by
    rw [hbase, R.test_mass C.K ν C.compact]
  exact IntegralDiagram.Convergence.ofVolumes T ν hM hN hl hu hv hw hw₀ I hz
    H.base.nonzero H.base.nonzero hI (H.bottom_mass _)
    ((congrArg ν (R.maximal_preimage C.K hw hN hN)).trans hm)
    ((congrArg ν (R.refined_preimage C.K hw₀ hu hv hc)).trans hm)
    hom hα ((H.bottom_scalar _).trans hβ)

end FlagTorus.Frame.Rectangle
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
