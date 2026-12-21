import Langlands.Endoscopy.Weighted.ShiftedCoverTransfer
import Langlands.Endoscopy.Weighted.EllipticRootFamily

/-! # The compact character from the induced barred group -/


noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie MulAction
open Nonstandard CentralProjection StableOrbit LieOrbitFactor LieTorusTwist TwistedConjugacy
open GaloisPointComparison LocalDuality Langlands.AlgebraicGeometry.PointTopology LieIntegralChart
open Ramification.Local Langlands.Ngo ClassFieldTheory.Local
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

open LocalGalois LocalGalois.Separable

namespace PinnedLieTarget

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (D : PinnedLieTarget M X T₀)

universe u
open Multiplicative Langlands.LinearAlgebra.RootDatumEllipticDescent

variable {D₀ K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : EllipticRootBase D₀ K B Γ E} (Y : EllipticRootFamily S) (q : S.Lift) (L : S.Bar)

/-- Torus coordinates comparing the pinned diagram with the lift and
    the induced group of the selected barred Levi. -/
structure InducedTorus where
  z : S.X.fixedM
  lift : QuotientGroup.mk (S.X.s * z.val) = q.val
  ambient : D.D.Y →+ D₀.Y
  parameter : ∀ y, (D.q.s y).toMul = (S.X.s * z.val) (ofAdd (ambient y))
  levi : M.datum.Y ≃+ B.Y
  restrict : ∀ y, ambient (D.T.f y) = S.i (S.j (levi y))
  roots : levi '' Set.range M.datum.datum.coroot = B.datum.coroot '' L.roots
  barred : ((Y.bar L).P.Gs ((Y.proj L).project q)).datum.Y ≃+ D.H.Y
  coroots : barred '' Set.range ((Y.bar L).P.Gs ((Y.proj L).project q)).datum.datum.coroot =
    Set.range D.H.datum.coroot
  torus : ∀ y, D.C.h (barred (((Y.bar L).P.Gs ((Y.proj L).project q)).placement.characters
    (levi y))) = y

namespace InducedTorus

variable {D Y q L} (A : D.InducedTorus Y q L)

def projected : (Y.bar L).Y.fixedM :=
  ⟨dualProjection (S.i.comp S.j) A.z.val, (Y.bar L).levi A.z.property⟩

omit [CharZero F] in
theorem projected_lift : QuotientGroup.mk ((Y.bar L).Y.s * A.projected.val) =
    ((Y.proj L).project q).val := by
  simp only [LiftProjection.project]
  rw [← A.lift, ← QuotientGroup.mk_mul, inv_mul_cancel_left, QuotientGroup.map_mk]
  rfl

omit [CharZero F] in
theorem evaluation (y : M.datum.Y) : D.T.dualPoint D.q.s (ofAdd y) =
    ((Y.bar L).Y.s * A.projected.val) (ofAdd (A.levi y)) := by
  change (D.q.s (D.T.f y)).toMul = _
  rw [A.parameter, A.restrict, (Y.bar L).parameter, S.parameter]
  rfl

omit [CharZero F] in
include A in
/-- Pull the coroot formula for the induced group back along the common
    torus. Only the roots of the selected Levi occur in this formula. -/
theorem coroot_iff (i : M.datum.I) :
    D.T.dualPoint D.q.s (ofAdd (M.datum.datum.coroot i)) = 1 ↔
    ∃ j, M.datum.datum.coroot i = D.C.h (D.H.datum.coroot j) := by
  let G := (Y.bar L).P.Gs ((Y.proj L).project q)
  let x := M.datum.datum.coroot i
  have hr : A.levi x ∈ B.datum.coroot '' L.roots := by
    rw [← A.roots]
    exact ⟨x, ⟨i, rfl⟩, rfl⟩
  have he := (Y.bar L).inducedRoots _ A.projected A.projected_lift
  rw [A.evaluation]
  constructor
  · intro h
    have hm : G.placement.characters (A.levi x) ∈ Set.range G.datum.datum.coroot := by
      unfold G
      rw [← he]
      exact ⟨_, ⟨hr, h⟩, rfl⟩
    have hn : A.barred (G.placement.characters (A.levi x)) ∈ Set.range D.H.datum.coroot := by
      rw [← A.coroots]
      exact ⟨_, hm, rfl⟩
    obtain ⟨j, hj⟩ := hn
    exact ⟨j, (A.torus x).symm.trans (congrArg D.C.h hj.symm)⟩
  · rintro ⟨j, hj⟩
    have hm : D.H.datum.coroot j ∈ Set.range D.H.datum.coroot := ⟨j, rfl⟩
    rw [← A.coroots, ← he] at hm
    obtain ⟨_, ⟨y, ⟨_, hy⟩, rfl⟩, heq⟩ := hm
    have hu : A.levi.symm y = x := by
      rw [← A.torus (A.levi.symm y), AddEquiv.apply_symm_apply, heq]
      exact hj.symm
    rw [show A.levi (M.datum.datum.coroot i) = y from (congrArg A.levi hu.symm).trans
      (A.levi.apply_symm_apply y)]
    exact hy

omit [CharZero F] in
include A in
theorem matchesRoot_iff (i : M.datum.I) :
    D.T.dualPoint D.q.s (ofAdd (M.datum.datum.coroot i)) = 1 ↔ ∃ j, D.C.MatchesRoot i j := by
  rw [A.coroot_iff]
  constructor
  · rintro ⟨j, hj⟩
    have hm := D.c.mate_matches D.h j
    have h : i = D.c.mate j := M.datum.datum.coroot.injective (hj.trans hm.1.symm)
    exact ⟨j, h.symm ▸ hm⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, hj.1⟩

variable {N : DiagramPinned F (SeparableClosure F)} [IsAffine N.group.X.left]
  {H : LocalFieldIntegralModel F N.group} (V : D.AdjointModel N H)

include A in
/-- Ramification detected using the induced coroot set. -/
theorem nontrivial (hr : D.J.barredInertia V.localData ≠ 1) : V.character ≠ 1 := by
  obtain ⟨σ, hn⟩ := (D.J.barredInertia_ne_one_iff V.localData).mp hr
  let I := V.coordinates
  let R := I.coverRoots V.cover.levi D.Z.pin_weights
  let C := D.m.pinnedChart D.c D.q D.h D.J D.Z
  have ho := D.C.inertia_obstruction D.U.original (D.T.dualPoint D.q.s)
    (fun i => (A.matchesRoot_iff i).mp) (D.J.tr σ.val) (D.J.based σ.val) hn σ.val (D.J.lift_f σ.val)
  obtain ⟨g, hg⟩ := LieIntegralChart.exists_ne_one C R V.localData
    (I.cover_pin_unramified V.cover.levi D.Z.pin_weights) (D.J.kappa D.h D.m.ε D.m.roots)
    I.unramified H I.torus I.basis I.closed I.equivariant D.Z.torus rfl σ ho
  obtain ⟨g, rfl⟩ := I.fromPinned.surjective g
  exact fun h => hg (DFunLike.congr_fun h g)

include A in
theorem detects (P : DiagramPinned F (SeparableClosure F)) (e : P.datum.datum.Aut ≃* D.H.datum.Aut)
    (hb : ∀ σ : Gal(SeparableClosure F/F), D.J.b (σ.restrictNormal D.L) = e (pinningStar P.pin σ).val)
    (hr : ∃ σ ∈ separableInertia F, (pinningStar P.pin σ).val ≠ 1) :
    ∃ g : N.integralPoints H, V.character g ≠ 1 ∧ ∀ X' : Space M.group,
      D.orbit.rationalFactor (D.m.coverTorusConjugation D.c D.q D.h D.J D.Z V.cover.levi
        V.coordinates g X') = (V.character g : ℂ) * D.orbit.rationalFactor X' := by
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp
    (A.nontrivial V ((D.ramified_iff V.localData P e hb).mpr hr))
  exact ⟨g, hg, fun X' =>
    (D.m.cover_torus_transformation D.c D.q D.h D.J D.Z V.cover.levi V.coordinates g X').1⟩

end InducedTorus
end PinnedLieTarget
end Langlands.Endoscopy.Weighted
