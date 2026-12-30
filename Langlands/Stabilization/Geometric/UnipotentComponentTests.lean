import Langlands.Stabilization.Geometric.UnipotentComponentPatterns

/-! # Original test comparison on designated components -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open GeometricTests RegularOrbit
attribute [local instance] Component.pointTopology partTopology

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {W : GlobalCentralTorus G} {ζ : W.Character} {V : Finset (Place F)}
    {δ : ζ.RegularStableClass V} {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    {K : ArchCompact W V} {L : LeviMeasuredPlaces.{0,0} ζ K}
    {f g : L.fullSpace} {x y : G.Points V}
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)

namespace LeviMeasuredPlaces.JointTest

variable (J : L.JointTest f) (A : L.FactorChoice δ)

/-- Support on a prescribed tuple of infinite components. -/
def SupportedOn (x : G.Points V) : Prop :=
  ∀ u, J.joint u ≠ 0 → ∀ w, (u (archPlace hV w)).1 = x.1 (archPlace hV w).val

theorem off_component (h : J.SupportedOn hV x) (p : InfinitePatterns δ)
    (hp : ¬ InComponent hV x p) : (J.integrals A).joint p = 0 := by
  apply MeasureTheory.integral_eq_zero_of_ae
  refine Filter.Eventually.of_forall fun z => ?_
  apply not_ne_iff.mp
  intro hn
  apply hp
  intro w
  let i := archPlace hV w
  exact ⟨_,A.mem i.val (p.val i),h _ hn w⟩

theorem sum_selected (h : J.SupportedOn hV x) :
    ∑ p, (J.integrals A).joint p = ∑ p : Selected hV δ x, (J.integrals A).joint p.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (InComponent (δ := δ) hV x) (J.integrals A).joint]
  exact (congrArg (_ + ·) (Finset.sum_eq_zero fun p _ =>
    J.off_component hV A h p.val p.property)).trans (add_zero _)

theorem sum_transversal (h : J.SupportedOn hV x) {b : ↥δ.orbits} (hx : x ∈ b.val.val)
    {Y : InfinitePlace F → Type} (s : ∀ w, Finset (Y w))
    (e : ∀ w, ComponentFactors δ (archPlace hV w).val (x.1 (archPlace hV w).val) ≃ ↥(s w)) :
    ∑ p, (J.integrals A).joint p =
      ∑ p : ↥(Fintype.piFinset s), (J.integrals A).joint ((transversalEquiv hV s hx e).symm p).val := by
  rw [J.sum_selected hV A h]
  exact (Equiv.sum_comp (transversalEquiv hV s hx e).symm
    (fun p => (J.integrals A).joint p.val)).symm

end LeviMeasuredPlaces.JointTest

variable {B C E H U Z : PlaceTests F} {b : B.Source} {c : C.Target}
    {e : E.Source} {h : H.Target} {u : U.Source} {z : Z.Target}
    {M : PlaceMatching b c} {N : PlaceMatching e h} {P : PlaceMatching u z}

namespace RegularOrbit.Factors

/-- Different components can be used for the two joint sums. Both
transversals must lead to the same ambient row and test. -/
structure ComponentPaths (N : PlaceMatching e h) (P : PlaceMatching u z)
    (M : PlaceMatching b c) (x y : G.Points V) (a a' : Factors δ) where
  place : {i : V // i.val.isRight} → FinitePlace F
  atPlace : ∀ i, i.val.val = Sum.inr (place i)
  row : ∀ i, (M.locus (.inr (place i))).regular
  test : ∀ i, (B (.inr (place i))).Test
  left : ∀ i, FinitePath N M (place i) (row i) (test i) (a.finite i)
  right : ∀ i, FinitePath P M (place i) (row i) (test i) (a'.finite i)
  arch : InfiniteData.regular (fun w => M.locus (.inl w))
  joint : B.infinite.Test
  infLeft : JointPath N M arch joint (fun p : Selected hV δ x => a.joint p.val)
  infRight : JointPath P M arch joint (fun p : Selected hV δ y => a'.joint p.val)

variable {hV}

theorem ComponentPaths.match_of_support {J : L.JointTest f} {J' : L.JointTest g}
    {A : L.FactorChoice δ}
    (R : ComponentPaths hV N P M x y (J.integrals A) (J'.integrals A))
    (hl : J.SupportedOn hV x) (hr : J'.SupportedOn hV y)
    (hn : (∏ i, (R.left i).J.r) * (∏ w, (R.infLeft.J w).r) =
      (∏ i, (R.right i).J.r) * (∏ w, (R.infRight.J w).r)) :
    (J.integrals A).Match (J'.integrals A) := by
  have ratio (α β : ℂˣ) (t : ℂ) : (α : ℂ) * t = ((α / β : ℂˣ) : ℂ) * ((β : ℂ) * t) := by
    rw [← mul_assoc,← Units.val_mul,div_mul_cancel]
  refine ⟨fun i => (R.left i).J.r / (R.right i).J.r,
    (∏ w, (R.infLeft.J w).r) / (∏ w, (R.infRight.J w).r),?_,?_,?_⟩
  · rw [Finset.prod_div_distrib,div_mul_div_comm,hn,div_self']
  · intro i
    rw [(R.left i).sum,(R.right i).sum]
    exact ratio _ _ _
  · rw [J.sum_selected hV A hl,J'.sum_selected hV A hr,R.infLeft.sum,R.infRight.sum]
    exact ratio _ _ _

theorem ComponentPaths.stable_sum {J : L.JointTest f} {J' : L.JointTest g}
    {A : L.FactorChoice δ}
    (R : ComponentPaths T.arch N P M x y (J.integrals A) (J'.integrals A))
    (hl : J.SupportedOn T.arch x) (hr : J'.SupportedOn T.arch y)
    (hn : (∏ i, (R.left i).J.r) * (∏ w, (R.infLeft.J w).r) =
      (∏ i, (R.right i).J.r) * (∏ w, (R.infRight.J w).r))
    (hc : A.Coherent) (hm : D.CommonRatio (A.productLifts T.arch hc))
    (hf : L.restrictHeight f ∈ T.space) (hg : L.restrictHeight g ∈ T.space) :
    D.regularStableSum δ ⟨_,hf⟩ = D.regularStableSum δ ⟨_,hg⟩ :=
  J.stable_sum A hc hm J' hf hg (R.match_of_support hl hr hn)

end RegularOrbit.Factors
end Langlands.Stabilization.Geometric
