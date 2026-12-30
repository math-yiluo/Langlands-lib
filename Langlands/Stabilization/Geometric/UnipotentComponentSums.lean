import Langlands.Stabilization.Geometric.UnipotentJointRepresentatives

/-! # Splitting a joint orbital sum over the represented components -/

noncomputable section
open Langlands.Global Langlands.TraceFormula Langlands.Endoscopy Langlands.Endoscopy.Global
open MeasureTheory
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open GeometricTests RegularOrbit OrbitalLift Ordinary.RationalTest
attribute [local instance] Component.pointTopology partTopology orbitMeasurableSpace
  component_group component_hausdorff component_locallyCompact place_secondCountable
  place_locallyCompact component_secondCountable

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {W : GlobalCentralTorus G} {V : Finset (Place F)} {ζ : W.Character}
    {K : ArchCompact W V} {L : LeviMeasuredPlaces.{0,0} ζ K}
    {δ : ζ.RegularStableClass V} {x : G.Points V}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}

namespace DistributionBasis.RegularLifts

variable (R : DistributionBasis.RegularLifts δ)

/-- Component tuples which occur in this class, counted once each. -/
def represented : Finset (G.Indices V) := Finset.univ.image R.component

theorem component_eq {o : ↥δ.orbits} (hx : x ∈ o.val.val) : x.1 = R.component o := by
  rw [← R.represents o] at hx
  obtain ⟨z,g,rfl⟩ := hx
  rfl

theorem mem_represented {o : ↥δ.orbits} (hx : x ∈ o.val.val) : x.1 ∈ R.represented :=
  Finset.mem_image.mpr ⟨o,Finset.mem_univ _,(R.component_eq hx).symm⟩

def orbitOf (i : ↥R.represented) : ↥δ.orbits := (Finset.mem_image.mp i.property).choose

def pointOf (i : ↥R.represented) : G.Points V :=
  ⟨R.component (R.orbitOf i),(R.point (R.orbitOf i)).val⟩

theorem pointOf_index (i : ↥R.represented) : (R.pointOf i).1 = i.val :=
  (Finset.mem_image.mp i.property).choose_spec.2

theorem pointOf_mem (i : ↥R.represented) : R.pointOf i ∈ (R.orbitOf i).val.val := by
  rw [← R.represents]
  exact W.mem_orbit _ _ _

end DistributionBasis.RegularLifts

namespace LeviMeasuredPlaces

private theorem pull_piece (L : LeviMeasuredPlaces.{0,0} ζ K) (i : G.Indices V)
    (f : G.Points V → ℂ) (q : ∀ w, (L.places.tests w).Index) :
    L.fullPull q (fun x => if x.1 = i then f x else 0) =
      if L.components q = i then L.fullPull q f else 0 := by
  funext y
  refine Quotient.inductionOn y fun z => ?_
  by_cases hi : L.components q = i
  · rw [ite_eq_left hi]
    exact ite_eq_left hi
  · rw [ite_eq_right hi]
    exact ite_eq_right hi

/-- Cut down the full test, before restricting the height. -/
def piece (i : G.Indices V) (f : L.fullSpace) : L.fullSpace := by
  refine ⟨fun x => if x.1 = i then f.val x else 0,mem_almostCompact.mpr ?_,?_⟩
  · intro k
    by_cases hi : G.indices V k = i
    · simp only [ite_eq_left hi]
      exact mem_almostCompact.mp f.property.1 k
    · simp only [ite_eq_right hi]
      exact Submodule.zero_mem _
  · intro q
    rw [pull_piece]
    split
    · exact f.property.2 q
    · exact integrable_zero _ _ _

theorem fullIntegral_piece (i : G.Indices V) (f : L.fullSpace)
    (q : ∀ w, (L.places.tests w).Index) :
    L.fullIntegral q (piece i f) = if L.components q = i then L.fullIntegral q f else 0 := by
  change (∫ z, L.fullPull q (fun x => if x.1 = i then f.val x else 0) z
    ∂(L.fullMeasure q).ν) = _
  rw [pull_piece]
  split
  · rfl
  · simp

namespace JointTest

variable (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) {f g : L.fullSpace} (J : L.JointTest f)

/-- The finite components are unique, so cutting the joint factor suffices. -/
def onPiece (i : G.Indices V) : L.JointTest (piece i f) where
  finite := J.finite
  joint u := if ∀ w, (u (archPlace hV w)).1 = i (archPlace hV w).val then J.joint u else 0
  product y := by
    have he : (∀ w, (atPlace (archPlace hV w).val y).1 = i (archPlace hV w).val) ↔ y.1 = i := by
      refine ⟨fun h => ?_,fun h w => congrFun h _⟩
      funext v
      rcases v with ⟨w|w,hw⟩
      · exact h w
      · exact (G.finite_index_subsingleton w).elim _ _
    dsimp only [piece]
    by_cases hy : y.1 = i
    · rw [ite_eq_left hy,ite_eq_left (he.mpr hy)]
      exact J.product y
    · rw [ite_eq_right hy,ite_eq_right (mt he.mp hy),mul_zero]

theorem supported_piece (x : G.Points V) : (J.onPiece hV x.1).SupportedOn hV x := by
  intro u hn
  by_contra he
  exact hn (ite_eq_right he)

theorem OnTuple.onPiece {B : InfiniteData F} {j : B.Label}
    {e : ∀ v, (B v).C (j v) = (G.localGroup (.inl v)).component (x.1 (archPlace hV v).val)}
    {g : B.Test} {k : ℂ} (h : J.OnTuple hV (x := x) e g k) :
    (J.onPiece hV x.1).OnTuple hV (x := x) e g k := by
  intro u y hy
  refine (ite_eq_left ?_).trans (h u y hy)
  intro w
  rw [hy w]
  rfl

theorem sum_onPieces (R : DistributionBasis.RegularLifts δ) (A : L.FactorChoice δ) :
    ∑ i : ↥R.represented, ∑ p, ((J.onPiece hV i.val).integrals A).product p =
      ∑ p, (J.integrals A).product p := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro p _
  obtain ⟨c,rfl⟩ := (patternsEquiv δ hV).surjective p
  let q := A.indices (project δ c)
  have hi : L.components q ∈ R.represented := R.mem_represented (A.mem_orbit c hV)
  have eq (i : ↥R.represented) :
      ((J.onPiece hV i.val).integrals A).product (patternsEquiv δ hV c) =
        if L.components q = i.val then L.fullIntegral q f else 0 :=
    ((J.onPiece hV i.val).full q).symm.trans (fullIntegral_piece i.val f q)
  rw [Finset.sum_congr rfl (fun i _ => eq i),Finset.sum_eq_single (⟨_,hi⟩ : ↥R.represented)]
  · rw [ite_eq_left rfl]
    exact J.full q
  · intro i _ hn
    exact ite_eq_right fun he => hn (Subtype.ext he.symm)
  · simp

theorem stable_sum_of_pieces (R : DistributionBasis.RegularLifts δ) (A : L.FactorChoice δ)
    (ha : A.Coherent) (hn : D.CommonRatio (A.productLifts T.arch ha)) (J' : L.JointTest g)
    (hf : L.restrictHeight f ∈ T.space) (hg : L.restrictHeight g ∈ T.space)
    (e : Equiv.Perm ↥R.represented)
    (hm : ∀ i, ((J.onPiece T.arch i.val).integrals A).Match
      ((J'.onPiece T.arch (e i).val).integrals A)) :
    D.regularStableSum δ ⟨_,hf⟩ = D.regularStableSum δ ⟨_,hg⟩ := by
  have he : ∑ c, (A.productLifts T.arch ha).value c (⟨_,hf⟩ : T.space) =
      ∑ c, (A.productLifts T.arch ha).value c (⟨_,hg⟩ : T.space) := by
    rw [J.integral_sum A ha hf,J'.integral_sum A ha hg,
      ← J.sum_onPieces T.arch R A,← J'.sum_onPieces T.arch R A]
    exact Fintype.sum_equiv e _ _ fun i => (hm i).sum_eq
  obtain ⟨a,h⟩ := DistributionBasis.CommonRatio.value D _ hn
  simp_rw [h] at he
  rw [← Finset.mul_sum,← Finset.mul_sum] at he
  rw [DistributionBasis.regularStableSum,LinearMap.sum_apply,LinearMap.sum_apply,
    ← Finset.sum_attach δ.orbits,← Finset.sum_attach δ.orbits,Finset.attach_eq_univ]
  exact mul_left_cancel₀ (Units.ne_zero a) he

end JointTest
end LeviMeasuredPlaces
end Langlands.Stabilization.Geometric
