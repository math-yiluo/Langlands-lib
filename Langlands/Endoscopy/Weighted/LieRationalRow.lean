import Langlands.Endoscopy.Weighted.LieRationalCancellation
import Langlands.Endoscopy.Weighted.ClassDescent

/-! # Rational representatives in a descended Lie row -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie MulAction
open Nonstandard StableOrbit LieOrbitFactor LieTorusTwist ClassFieldTheory.Local TwistedConjugacy
open GaloisPointComparison LocalDuality Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

universe u i j

namespace Unramified.SCRefinement

variable {G : Type*} [Group G] {J : Type*} (A : SCRefinement G J)
  {R V : Type*} [Group R] [MulAction R V] (σ : A.S ≃* R) (e : A.W ↪ V)
  (he : ∀ s : A.S, ∀ w, e (A.π s • w) = σ s • e w)

include he in
private theorem orbit_iff (x y : A.W) :
    e x ∈ MulAction.orbit R (e y) ↔ x ∈ MulAction.orbit A.π.range y := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨s, rfl⟩ := σ.surjective g
    exact ⟨⟨A.π s, s, rfl⟩, e.injective ((he s y).trans hg)⟩
  · rintro ⟨⟨g, s, rfl⟩, hg⟩
    exact ⟨σ s, (he s y).symm.trans (congrArg e hg)⟩

include he in
/-- Transport the refined orbit representatives to the rational space used by the factor.
    `idx` and `hp` specify the actual index and point of the weighted integral. -/
theorem representatives {I : Type*} (idx : (Σ x, A.orbit x) ≃ I) (p : I → V)
    (hp : ∀ c, p (idx c) = e (scOrbitPoint A.π A.pr A.X c)) :
    LieOrbitRepresentatives R (e '' (A.pr '' A.C)) p where
  mem i := by
    obtain ⟨c, rfl⟩ := idx.surjective i
    exact ⟨_, A.refined.mem c, (hp c).symm⟩
  covers := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨c, hc⟩ := A.refined.covers v hv
    exact ⟨idx c, (hp c).symm ▸ (A.orbit_iff σ e he _ _).mpr hc⟩
  separates i j h := by
    obtain ⟨c, rfl⟩ := idx.surjective i
    obtain ⟨d, rfl⟩ := idx.surjective j
    rw [hp, hp] at h
    exact congrArg idx (A.refined.separates c d ((A.orbit_iff σ e he _ _).mp h))

end Unramified.SCRefinement

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {R : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom R.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {x : Fixed K R}
  (d : LieOrbitFactor (Points K R) x (affinePoints T.toGrp (CommAlgCat.of F K)))

/-- Evaluate a geometric orbit factor on the rational image of each integral's point. -/
def LieOrbitFactor.row (W : LieSumData F) (m : W.Measures) (f : W.L → Space R) (a : ℂ) :
    LieDescentRow F where
  D := W
  m := m
  factor c := d.rationalFactor (f (W.point c))
  scalar := a

namespace LieIntegralChart

variable {d} {E : Type u} [Field E] [Algebra F E] [IsGalois F E]
  [Algebra E K] [IsScalarTower F E K] [IsAlgClosed K] [IsGalois F K]
  [IsAffine R.X.left] [LocallyOfFiniteType R.X.hom]
  (hR : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap F K)).obj R))
  {D : BasedDatum.{i,j,j}} {A : LieTorusTwist D (E ≃ₐ[F] E)}
  {hc : Subgroup.center (Points K R) ≤ isotropy (Points K R) x}
  (C : LieMatchingChart T A d hc) {M : Type*} [AddCommGroup M] (B : LieAmbientRoots A M)
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (O : LocalField.TopologicalData F E)
  {G : GroupScheme (Spec (CommRingCat.of F))} (H : LocalFieldIntegralModel F G)
  {N : Type u} [Finite N]
  (i : splitTorus (Spec (CommRingCat.of ↥O.Integers)) N ⟶ (lieModelExtension O H).group)
  (b : Module.Basis N ℤ M) (hi : IsClosedSubgroup i)
  (he : ∀ (τ : K ≃ₐ[F] K) q, incl O H i B.action b K (τ • q) =
    GaloisPoint.conjugate F K G τ (incl O H i B.action b K q))

/-- A detecting element and transport of the corresponding weighted terms give
    the adjoint cancellation criterion for the descended row. -/
theorem row_cancels (W : LieSumData F) (m : W.Measures) (f : W.L → Space R) (a : ℂ)
    (P : LieOrbitRepresentatives (rationalPoints R) (rationalStableOrbit x) (fun c => f (W.point c)))
    (g : integralTorus O H i B.action b K) (hg : character C B O H i b hi he g ≠ 1)
    (change : ∀ r s,
      conjugation hR C B O H i b hi he g (f (W.point r)) ∈ orbit (rationalPoints R) (f (W.point s)) →
        Nonempty (W.TermTransport m r s)) :
    (d.row W m f a).Cancels := by
  obtain ⟨t, ht⟩ := C.projectRoots_lift B _ (coordinates_fixed O H i B.action b hi he g)
  rw [character_eq C B O H i b hi he g t ht] at hg
  refine ⟨K ≃ₐ[F] K, Points K R, Additive (lieKernel R K),
    affinePoints T.toGrp (CommAlgCat.of F K), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    x, d, hc, t, fun Y => (extend K R (f Y)).val, hg, extend_representatives P, rfl, ?_⟩
  intro r s hrs
  rw [← extend_conjugation hR C B O H i b hi he g t.val ht, extend_mem_orbit_iff] at hrs
  exact change r s hrs

end LieIntegralChart
end Langlands.Endoscopy.Weighted
