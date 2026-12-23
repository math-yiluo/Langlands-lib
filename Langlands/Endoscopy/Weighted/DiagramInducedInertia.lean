import Langlands.Endoscopy.Weighted.DiagramBarredLift
import Langlands.Endoscopy.Weighted.DiagramFaceChart
import Langlands.Endoscopy.Weighted.LeviCompactPermutation

/-! # Detecting ramification from the projected barred lift -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie MulAction
open Nonstandard CentralProjection StableOrbit LieOrbitFactor LieTorusTwist TwistedConjugacy
open GaloisPointComparison LocalDuality Langlands.AlgebraicGeometry.PointTopology
open Langlands.Ngo ClassFieldTheory.Local LocalGalois LocalGalois.Separable Multiplicative
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

namespace CoveringLevi.PinnedLieTarget

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (D : PinnedLieTarget M X T₀)
  {N : DiagramPinned F (SeparableClosure F)} [IsAffine N.group.X.left]
  (V : LiePinnedCover M N) {O : LocalField.TopologicalData F D.L}
  {H₀ : LocalFieldIntegralModel F N.group} (I : LiePinnedIntegral O N H₀)

/-- Only the neutral coroots of the actual covering Levi are tested. -/
def NeutralRoots (D : CoveringLevi.PinnedLieTarget M X T₀) : Prop :=
  ∀ i, D.T.dualPoint D.q.s (ofAdd (M.datum.datum.coroot i)) = 1 → ∃ j, D.C.MatchesRoot i j

/-- The inertia obstruction from neutral roots produces a nontrivial
    character on the ambient integral torus. -/
theorem nontrivial_of_neutral (hm : D.NeutralRoots) (hr : D.J.barredInertia O ≠ 1) :
    D.multiplier V I ≠ 1 := by
  obtain ⟨σ, hn⟩ := (D.J.barredInertia_ne_one_iff O).mp hr
  let R := I.coverRoots V.levi D.Z.pin_weights
  let C := D.m.leviPinnedChart D.c D.q D.h D.J D.Z
  have ho := D.C.inertia_obstruction D.U.original (D.T.dualPoint D.q.s) hm
    (D.J.tr σ.val) (D.J.based σ.val) hn σ.val (D.J.lift_f σ.val)
  obtain ⟨g, hg⟩ := LieIntegralChart.exists_ne_one C R O
    (I.cover_pin_unramified V.levi D.Z.pin_weights) (D.J.kappa D.h D.m.ε D.m.roots)
    I.unramified H₀ I.torus I.basis I.closed I.equivariant D.Z.torus rfl σ ho
  obtain ⟨g, rfl⟩ := I.fromPinned.surjective g
  exact fun h => hg (DFunLike.congr_fun h g)

end CoveringLevi.PinnedLieTarget

namespace DiagramForwardEllipticFace

universe u

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  [NormedField L] [Algebra F L] [CharZero L] [IsUltrametricDist L]
  [CompleteSpace L] [FiniteDimensional F L] [Algebra L (SeparableClosure F)]
  {m a h b g p r n : DiagramPinned F (SeparableClosure F)}
  {X : DiagramLieData m a h b g} {I : DiagramInnerData X p}
  (E : DiagramForwardEllipticFace I r)
  {S T₀ : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom S.toGrp.X.hom]
  {R : DiagramRootChart E.small.lattice L S}
  {t : DiagramTorusMatch R} {D : DiagramShiftData E.small n} {Y : m.lie}
  {x : r.lie} {D₀ K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ]
  {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S₀ : EllipticRootBase D₀ K B Γ V} {Y₀ : EllipticRootFamily S₀} {L₀ : S₀.Bar} {q : S₀.Lift}

/-- On the shifted class, the induced comparison before restriction to
    the face suffices for every neutral coroot in the pinned target. -/
theorem neutralRoots (full : Function.Surjective I.ambient) (A : t.FiniteShift D Y)
    (hx : x ∈ stableToralClass r.pin (E.small.point t.geometricBarred))
    (P : (A.shifted hx).PinnedChart T₀) (U : X.BarredLift Y₀ L₀ q P.q.s) :
    P.target.NeutralRoots := U.matches_of_neutral E full

end DiagramForwardEllipticFace

namespace ShiftedClass.PinnedChart

universe a b i j k

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M N : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {B : ShiftedClass M X}
  (P : B.PinnedChart T₀)

variable [IsAffine N.group.X.left] (V : LiePinnedCover M N)
  {O : LocalField.TopologicalData F P.L} {H : LocalFieldIntegralModel F N.group}
  (I : LiePinnedIntegral O N H)
  (hm : P.target.NeutralRoots)
  (hr : ∃ σ ∈ separableInertia F, (pinningStar B.h.pin σ).val ≠ 1)

include hm hr in
theorem detects : P.multiplier V I ≠ 1 :=
  P.target.nontrivial_of_neutral V I hm ((P.ramified_iff O).mpr hr)

variable [IsAffine M.group.X.left] (face : V.Face)

include I face hm hr in
/-- The full ramified transformation and cancellation criterion for the
    covering class, with its given rational origin. -/
theorem ramified_of_neutral :
    HasRamifiedLieTransformation.{a,b,i,j,k} V H X
      (stableToralClass M.pin (B.I.point (B.L.barredPoint B.u B.v))) P.target.orbit.rationalFactor := by
  refine ⟨P.multiplier V I, P.detects V I hm hr, ?_, P.transform V I face, ?_⟩
  · intro g Y
    refine ⟨_, (P.m.differential_leviTorusConjugation P.target.c P.q P.fold P.target.J P.Z
      V face I g Y).symm, fun Y' he => ?_⟩
    exact ((P.m.ambient_conjugation_iff_of_levi P.target.c P.q P.fold P.target.J P.Z
      V face I g Y Y').mp he).symm
  · rw [P.point]
    intro _ W meas f z p g hg change
    exact P.m.ambient_row_cancels_of_levi P.target.c P.q P.fold P.target.J P.Z V face I
      P.origin W meas f z p g hg change

/-- A single unramified splitting field suffices for all shifted classes
    on the face satisfying the neutral root criterion. -/
theorem ramified_above {G : DiagramPinned F (SeparableClosure F)}
    {ν : G.datum.Y} (D : DiagramStandardFace G M ν)
    (hd : ∀ i ∈ G.datum.simple, 0 ≤ G.datum.datum.root' i ν)
    (A : DiagramAdjointMap G N) (hc : N.RationalChamber) (Q : LiePinnedModel N H) :
    ∃ E : FiniteGaloisIntermediateField F (SeparableClosure F),
      E.toIntermediateField ≤ inertiaFixedField F ∧
      ∀ (x : Space M.group) (C : ShiftedClass M x)
        (T : CommGroupScheme (Spec (CommRingCat.of F))) (R : C.PinnedChart T),
      E.toIntermediateField ≤ (IsScalarTower.toAlgHom F R.L (SeparableClosure F)).fieldRange →
      R.target.NeutralRoots →
      (∃ σ ∈ separableInertia F, (pinningStar C.h.pin σ).val ≠ 1) →
      HasRamifiedLieTransformation.{a,b,i,j,k} (A.cover D hc) H x
        (stableToralClass M.pin (C.I.point (C.L.barredPoint C.u C.v))) R.target.orbit.rationalFactor := by
  obtain ⟨E⟩ := Q.exists_stage
  refine ⟨E.field, E.unramified, ?_⟩
  intro x C T R contains neutral ram
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  let O := LocalField.canonicalTopologicalData F R.L (by
    intro x y
    rw [localNormedField_le, (ValuativeRel.valuation F).vle_iff_le])
  exact R.ramified_of_neutral (A.cover D hc) (E.atStage O contains) neutral ram (A.face D hc hd)

end ShiftedClass.PinnedChart
end Langlands.Endoscopy.Weighted
