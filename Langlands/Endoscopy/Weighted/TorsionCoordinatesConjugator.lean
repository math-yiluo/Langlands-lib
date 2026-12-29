import Langlands.Endoscopy.Weighted.TorsionCoordinatesTorus
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.MaximalSplitComparison
import Langlands.GroupScheme.Rational.SteinbergFactorGaloisTransport

/-! # Conjugating two unramified maximal tori over the maximal unramified extension -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj ValuativeRel

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Weighted.Unramified.TorsionCoordinatesConjugator

open GroupScheme CharZeroLocalField Langlands.Geometry.Building LocalGalois.Separable
open GaloisPointComparison CategoryTheory.CartesianMonoidalCategory

section Points

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- Actual affine points commute with pullback of a scheme map. -/
theorem affineBaseChangeEquiv_map
    {X Y : GroupScheme (Spec (CommRingCat.of k))} (f : X.X ⟶ Y.X)
    {A : Type} [CommRing A] [Algebra k A] [Algebra K A] [IsScalarTower k K A]
    (x : Lie.AffinePoints ((GroupScheme.baseChange (algebraBaseMap k K)).obj X) A) :
    Lie.affineBaseChangeEquiv k K Y A (x ≫ (Over.pullback (algebraBaseMap k K)).map f) =
      Lie.affineBaseChangeEquiv k K X A x ≫ f := by
  apply Over.OverMorphism.ext
  simp only [Lie.affineBaseChangeEquiv_left]
  change (x.left ≫ ((Over.pullback (algebraBaseMap k K)).map f).left) ≫ _ =
    (x.left ≫ _) ≫ f.left
  simp only [Over.pullback_map_left, Category.assoc, pullback.lift_fst]
  rfl

end Points

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "Ω" => SeparableClosure F
local notation "A" => CommAlgCat.of F (SeparableClosure F)

omit [CharZero F] in
set_option maxHeartbeats 800000 in
/-- Two maximal tori of a connected reductive group which split over the maximal unramified
extension are conjugate by a point over that extension. -/
theorem exists_conjugator {H : GroupScheme (Spec (CommRingCat.of F))}
    (hH : IsConnectedReductive H) {S U : CommGroupScheme (Spec (CommRingCat.of F))}
    (s : S.toGrp ⟶ H) (u : U.toGrp ⟶ H) (hs : IsMaximalTorus s) (hu : IsMaximalTorus u)
    (hS : IsSplitTorus
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj S.toGrp))
    (hU : IsSplitTorus
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj U.toGrp)) :
    ∃ y ∈ (H.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)).range,
      (affinePointsTarget S.toGrp s A).range.map (MulAut.conj y).toMonoidHom =
        (affinePointsTarget U.toGrp u A).range := by
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have : Smooth H.X.hom := hH.smooth
  let k := ↥(inertiaFixedField F)
  let B := GroupScheme.baseChange (algebraBaseMap F k)
  let C := CommGroupScheme.baseChange (algebraBaseMap F k)
  have hHk : IsConnectedReductive (B.obj H) := hH.baseChange_fieldPoint _
  have hsk : IsMaximalTorus (T := C.obj S) (B.map s) :=
    (maximalTorusBaseChange F k H S s hs.1 hs.2.1).mp hs
  have huk : IsMaximalTorus (T := C.obj U) (B.map u) :=
    (maximalTorusBaseChange F k H U u hu.1 hu.2.1).mp hu
  obtain ⟨g, e, hge⟩ := (maximalSplitTorusConjugacy k (B.obj H) hHk).1 (C.obj S) (C.obj U)
    (B.map s) (B.map u) (hsk.isMaximalSplitTorus hS) (huk.isMaximalSplitTorus hU)
  let y := H.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)
    (baseChangeCoeffEquiv F k H g)
  refine ⟨y, ⟨_, rfl⟩, ?_⟩
  -- The conjugation identity on geometric points.
  let β := fun (G : GroupScheme (Spec (CommRingCat.of F))) =>
    Lie.affineBaseChangeEquiv F k G Ω
  let X := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Ω))
  have hgΩ : β H ((B.obj H).constantPoint g X) = y := by
    have h := Lie.affineBaseChangeEquiv_constantPoint F k H Ω g
    have ht : toUnit X ≫ g = (B.obj H).constantPoint g X := by
      change _ = Over.homMk _ _ ≫ g
      congr 1
    rw [ht] at h
    rw [h]
    rfl
  have hmap (G G' : GroupScheme (Spec (CommRingCat.of F))) (f : G ⟶ G')
      (x : Lie.AffinePoints (B.obj G) Ω) :
      β G' (x ≫ (B.map f).hom.hom) = β G x ≫ f.hom.hom :=
    affineBaseChangeEquiv_map f.hom.hom x
  have hge' : e.hom.hom.hom ≫ (B.map u).hom.hom =
      (B.map s).hom.hom ≫ ((B.obj H).innerIso g).hom.hom.hom := by
    have h := congrArg (fun φ => φ.hom.hom) hge
    simp only [Grp.comp_hom_hom] at h
    exact h.symm
  have hinv : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ :=
    congrArg (fun φ => φ.hom.hom) e.inv_hom_id
  have key (x : Lie.AffinePoints (B.obj S.toGrp) Ω) :
      y * affinePointsTarget S.toGrp s A (β S.toGrp x) * y⁻¹ =
        affinePointsTarget U.toGrp u A (β U.toGrp (x ≫ e.hom.hom.hom)) := by
    rw [affinePointsTarget_apply, affinePointsTarget_apply, ← hmap, ← hmap, ← hgΩ, ← map_inv,
      ← map_mul, ← map_mul]
    congr 1
    rw [Category.assoc, hge', ← Category.assoc, comp_innerIso_hom]
  ext a
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    refine ⟨β U.toGrp ((β S.toGrp).symm b ≫ e.hom.hom.hom), ?_⟩
    rw [← key, MulEquiv.apply_symm_apply]
    rfl
  · rintro ⟨z, rfl⟩
    refine ⟨_, ⟨β S.toGrp ((β U.toGrp).symm z ≫ e.inv.hom.hom), rfl⟩, ?_⟩
    change y * _ * y⁻¹ = _
    rw [key, Category.assoc, hinv]
    erw [Category.comp_id]
    rw [MulEquiv.apply_symm_apply]

end Langlands.Endoscopy.Weighted.Unramified.TorsionCoordinatesConjugator
