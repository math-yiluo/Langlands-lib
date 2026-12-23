import Langlands.Endoscopy.Weighted.ShiftedPinnedChart
import Langlands.Endoscopy.Weighted.DiagramRamifiedLie
import Langlands.Endoscopy.Weighted.CoveringLevi.DiagramLieAmbient

/-! # Compact conjugation of the shifted Lie factor -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ShiftedClass.PinnedChart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie MulAction
open Nonstandard CentralProjection StableOrbit LieOrbitFactor LieTorusTwist TwistedConjugacy
open GaloisPointComparison LocalDuality Langlands.AlgebraicGeometry.PointTopology
open Langlands.Ngo ClassFieldTheory.Local LocalGalois LocalGalois.Separable
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

universe a b i j k

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M N : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {B : ShiftedClass M X}
  (P : B.PinnedChart T₀)

/-- The support is the covering class of the shifted parameter. -/
theorem support (Y : Space M.group) : P.target.orbit.rationalFactor Y ≠ 0 ↔
    Y ∈ stableToralClass M.pin (B.I.point (B.L.barredPoint B.u B.v)) := by
  rw [P.point]
  exact P.m.rationalFactor_ne_zero_of_levi P.target.c P.q P.fold P.target.J P.Z P.origin Y

theorem ramified_iff (O : LocalField.TopologicalData F P.target.L) :
    P.target.J.barredInertia O ≠ 1 ↔
    ∃ σ ∈ separableInertia F, (pinningStar B.h.pin σ).val ≠ 1 := by
  rw [P.target.J.barredInertia_ne_one_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨τ, hτ, ht⟩ := (LiePinnedModel.embedded_inertia O σ.val).mp σ.property
    refine ⟨τ, hτ, fun e => hσ ?_⟩
    rw [← ht, P.barred, e]
    rfl
  · rintro ⟨τ, hτ, ht⟩
    refine ⟨⟨τ.restrictNormal P.target.L, (LiePinnedModel.embedded_inertia O _).mpr ⟨τ, hτ, rfl⟩⟩, ?_⟩
    change P.target.J.b (τ.restrictNormal P.target.L) ≠ 1
    rw [P.barred]
    exact ht

variable [IsAffine N.group.X.left] (V : LiePinnedCover M N)
  {O : LocalField.TopologicalData F P.L} {H : LocalFieldIntegralModel F N.group}
  (I : LiePinnedIntegral O N H)

/-- The multiplier on the integral subgroup of the rational adjoint torus. -/
def multiplier : N.integralPoints H →* ℂˣ :=
  P.m.leviCoverTorusCharacter P.target.c P.q P.fold P.target.J P.Z V.levi I

variable (hf : HasDiagramFirstRoots B.I.lattice (P.R.point P.m.ε) P.q.s)
  (hr : ∃ σ ∈ separableInertia F, (pinningStar B.h.pin σ).val ≠ 1)

include hf hr in
theorem nontrivial : P.multiplier V I ≠ 1 :=
  P.m.leviCoverTorusCharacter_ne_one P.target.c P.q P.fold P.target.J P.Z V.levi I hf
    ((P.ramified_iff O).mpr hr)

variable (face : V.Face)

include face in
theorem transform (g : N.integralPoints H) (Y Y' : Space M.group)
    (he : g.val • V.differential Y = V.differential Y') :
    P.target.orbit.rationalFactor Y' = (P.multiplier V I g : ℂ) * P.target.orbit.rationalFactor Y ∧
    P.target.orbit.rationalFactor Y = (P.multiplier V I g : ℂ)⁻¹ * P.target.orbit.rationalFactor Y' :=
  P.m.ambient_transformation_of_levi P.target.c P.q P.fold P.target.J P.Z V face I g Y Y' he

variable [IsAffine M.group.X.left]

include face in
/-- Any element detected by the multiplier moves every rational orbit
    in the stable class. -/
theorem moves (g : N.integralPoints H) (hg : P.multiplier V I g ≠ 1)
    (Y : Space M.group) (hY : Y ∈ stableToralClass M.pin (B.I.point (B.L.barredPoint B.u B.v))) :
    g.val • V.differential Y ∉ MulAction.orbit V.rationalImage (V.differential Y) := by
  let Y' := P.m.leviCoverTorusConjugation P.target.c P.q P.fold P.target.J P.Z V.levi I g Y
  have he : g.val • V.differential Y = V.differential Y' :=
    (P.m.differential_leviTorusConjugation P.target.c P.q P.fold P.target.J P.Z V face I g Y).symm
  have hm := (P.transform V I face g Y Y' he).1
  have hn := (P.support Y).mpr hY
  have hn' : P.target.orbit.rationalFactor Y' ≠ 0 := by
    rw [hm]
    exact mul_ne_zero (Units.ne_zero _) hn
  intro h
  rw [he, V.differential_mem_orbit_iff, ← extend_mem_orbit_iff (SeparableClosure F)] at h
  have e : P.target.orbit.rationalFactor Y' = P.target.orbit.rationalFactor Y :=
    P.target.orbit.factor_of_orbit (P.target.orbit.factor_ne_zero.mp hn')
      (P.target.orbit.factor_ne_zero.mp hn) h
  apply hg
  apply Units.ext
  exact mul_right_cancel₀ hn (hm.symm.trans (e.trans (one_mul _).symm))

include I face hf hr in
/-- The full ramified transformation and cancellation criterion for the
    covering class, with its given rational origin. -/
theorem ramified :
    HasRamifiedLieTransformation.{a,b,i,j,k} V H X
      (stableToralClass M.pin (B.I.point (B.L.barredPoint B.u B.v))) P.target.orbit.rationalFactor := by
  refine ⟨P.multiplier V I, P.nontrivial V I hf hr, ?_, P.transform V I face, ?_⟩
  · intro g Y
    refine ⟨_, (P.m.differential_leviTorusConjugation P.target.c P.q P.fold P.target.J P.Z
      V face I g Y).symm, fun Y' he => ?_⟩
    exact ((P.m.ambient_conjugation_iff_of_levi P.target.c P.q P.fold P.target.J P.Z
      V face I g Y Y').mp he).symm
  · rw [P.point]
    intro _ W meas f z p g hg change
    exact P.m.ambient_row_cancels_of_levi P.target.c P.q P.fold P.target.J P.Z V face I
      P.origin W meas f z p g hg change

/-- One unramified extension suffices for every shifted chart on the face.
    Its field of definition depends only on the integral torus. -/
theorem ramified_on_face {G : DiagramPinned F (SeparableClosure F)}
    {ν : G.datum.Y} (D : DiagramStandardFace G M ν)
    (hd : ∀ i ∈ G.datum.simple, 0 ≤ G.datum.datum.root' i ν)
    (A : DiagramAdjointMap G N) (hc : N.RationalChamber) (Q : LiePinnedModel N H) :
    ∃ E : FiniteGaloisIntermediateField F (SeparableClosure F),
      E.toIntermediateField ≤ inertiaFixedField F ∧
      ∀ (x : Space M.group) (C : ShiftedClass M x)
        (T : CommGroupScheme (Spec (CommRingCat.of F))) (R : C.PinnedChart T),
      E.toIntermediateField ≤ (IsScalarTower.toAlgHom F R.L (SeparableClosure F)).fieldRange →
      HasDiagramFirstRoots C.I.lattice (R.R.point R.m.ε) R.q.s →
      (∃ σ ∈ separableInertia F, (pinningStar C.h.pin σ).val ≠ 1) →
      HasRamifiedLieTransformation.{a,b,i,j,k} (A.cover D hc) H x
        (stableToralClass M.pin (C.I.point (C.L.barredPoint C.u C.v))) R.target.orbit.rationalFactor := by
  obtain ⟨E⟩ := Q.exists_stage
  refine ⟨E.field, E.unramified, ?_⟩
  intro x C T R contains first ram
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  let O := LocalField.canonicalTopologicalData F R.L (by
    intro x y
    rw [localNormedField_le, (ValuativeRel.valuation F).vle_iff_le])
  exact R.ramified (A.cover D hc) (E.atStage O contains) first ram (A.face D hc hd)

end Langlands.Endoscopy.Weighted.ShiftedClass.PinnedChart
