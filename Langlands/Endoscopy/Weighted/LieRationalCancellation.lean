import Langlands.Endoscopy.Weighted.LieIntegralConjugation
import Langlands.Endoscopy.Weighted.LieIntegralDetection
import Langlands.Endoscopy.Weighted.LieTermTransport

/-! # Weighted cancellation on the rational Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie MulAction
open Nonstandard StableOrbit LieOrbitFactor LieTorusTwist ClassFieldTheory.Local TwistedConjugacy
open GaloisPointComparison LocalDuality Langlands.AlgebraicGeometry.PointTopology
open Ramification.Local Langlands.Ngo
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

universe u i j

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {R : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom R.X.hom]

namespace GeometricLie

/-- Rational vectors in a specified geometric orbit. -/
def rationalStableOrbit (x : Fixed K R) : Set (Space R) :=
  {Y | (extend K R Y).val ∈ orbit (Points K R) x.val}

variable [IsGalois F K] [IsAffine R.X.left] [LocallyOfFiniteType R.X.hom]

theorem extend_mem_orbit_iff (K : Type u) [Field K] [Algebra F K] [IsGalois F K]
    (Y Z : Space R) :
    (extend K R Y).val ∈ orbit (fixedGroup (K ≃ₐ[F] K) (Points K R)) (extend K R Z).val ↔
      Y ∈ orbit (rationalPoints R) Z := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F K R a.val).mpr a.property
    refine ⟨(AffineWeil.sectionsCoeffEquiv F R).symm b, ?_⟩
    apply Lie.lieKernelMapLinear_base_injective F K R
    change (extend K R ((AffineWeil.sectionsCoeffEquiv F R).symm b • Z)).val = (extend K R Y).val
    rw [extend_smul, MulEquiv.apply_symm_apply, hb]
    exact ha
  · rintro ⟨a, ha⟩
    refine ⟨⟨GaloisPoint.extend F K R (AffineWeil.sectionsCoeffEquiv F R a),
      fun σ => GaloisPoint.conjugate_extend F K R σ _⟩, ?_⟩
    rw [← ha, extend_smul]
    rfl

theorem extend_representatives {I : Type*} {x : Fixed K R} {p : I → Space R}
    (P : LieOrbitRepresentatives (rationalPoints R) (rationalStableOrbit x) p) :
    LieOrbitRepresentatives (fixedGroup (K ≃ₐ[F] K) (Points K R))
      (orbit (Points K R) x.val ∩ fixedPoints (K ≃ₐ[F] K) (Additive (lieKernel R K)))
      (fun i => (extend K R (p i)).val) where
  mem i := ⟨P.mem i, (extend K R (p i)).property⟩
  covers Y hY := by
    obtain ⟨Z, hZ⟩ := (fixedEquiv K R).surjective ⟨Y, hY.2⟩
    have e : (extend K R Z).val = Y := congrArg Subtype.val hZ
    obtain ⟨i, hi⟩ := P.covers Z (show (extend K R Z).val ∈ orbit (Points K R) x.val by
      rw [e]; exact hY.1)
    exact ⟨i, e ▸ (extend_mem_orbit_iff K Z (p i)).mpr hi⟩
  separates i j h := P.separates i j ((extend_mem_orbit_iff K (p j) (p i)).mp h)

end GeometricLie

namespace LieIntegralChart

variable {E : Type u} [Field E] [Algebra F E] [IsGalois F E]
  [Algebra E K] [IsScalarTower F E K] [IsAlgClosed K] [IsGalois F K]
  [IsAffine R.X.left] [LocallyOfFiniteType R.X.hom]
  (hR : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap F K)).obj R))
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {x : Fixed K R}
  {d : LieOrbitFactor (Points K R) x (affinePoints T.toGrp (CommAlgCat.of F K))}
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
  (W : LieSumData F) (m : W.Measures) (f : W.L → Space R)
  (P : LieOrbitRepresentatives (rationalPoints R) (rationalStableOrbit x) (fun c => f (W.point c)))
  (change : ∀ g : integralTorus O H i B.action b K, ∀ r s,
    conjugation hR C B O H i b hi he g (f (W.point r)) ∈ orbit (rationalPoints R) (f (W.point s)) →
      Nonempty (W.TermTransport m r s))

include P change in
/-- A nontrivial character on the integral torus forces cancellation. -/
theorem value_zero (g : integralTorus O H i B.action b K)
    (hg : character C B O H i b hi he g ≠ 1) :
    W.value m (fun c => d.rationalFactor (f (W.point c))) = 0 := by
  obtain ⟨t, ht⟩ := C.projectRoots_lift B _ (coordinates_fixed O H i B.action b hi he g)
  rw [character_eq C B O H i b hi he g t ht] at hg
  apply W.value_zero m d hc t hg (fun Y => (extend K R (f Y)).val) (extend_representatives P)
  intro r s hrs
  rw [← extend_conjugation hR C B O H i b hi he g t.val ht, extend_mem_orbit_iff] at hrs
  obtain ⟨e⟩ := change g r s hrs
  exact e.term_eq

include P change in
/-- A Weyl obstruction for one inertia element suffices for weighted cancellation. -/
theorem ramified_value_zero [IsAffine G.X.left] [FiniteDimensional F E] [IsSepClosure F K]
    (hpin : ∀ g : inertia O F, A.pin g.val = 1) (κ : fixedDual A.original)
    (hu : ∀ (g : inertia O F) m, B.action g.val m = m)
    (hT : IsTorus T.toGrp)
    (hχ : d.χ = descendedTate F K T hT (A.dualEquiv T C.split C.ident C.transport K κ))
    (σ : inertia O F)
    (hr : ∀ w : D.datum.weylGroup, (∀ y, A.original σ.val⁻¹ y = w.val.coweightMap y) →
      w ∉ dualRootWeyl D κ.val) :
    W.value m (fun c => d.rationalFactor (f (W.point c))) = 0 := by
  obtain ⟨g, hg⟩ := exists_ne_one C B O hpin κ hu H i b hi he hT hχ σ hr
  exact value_zero hR C B O H i b hi he W m f P change g hg

end LieIntegralChart
end Langlands.Endoscopy.Weighted
