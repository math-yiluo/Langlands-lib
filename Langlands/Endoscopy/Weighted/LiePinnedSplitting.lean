import Langlands.Endoscopy.Weighted.LieSplittingChart
import Langlands.Endoscopy.Weighted.LieRationalCancellation
import Langlands.Endoscopy.Weighted.DiagramLieParameter
import Langlands.Endoscopy.Weighted.StableToralClassProof
import Langlands.GroupScheme.Reductive.SplitRootKernelCenterProof

/-! # The pinned torus of the rational Lie orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard ConnectedCentreDatum GeometricLie RationalLie StableOrbit
open LieTorusTwist LieLatticePoints Multiplicative
open scoped _root_.CategoryTheory.MonObj

variable {F L K : Type} [Field F] [Field L] [Algebra F L] [IsGalois F L]
  [Field K] [Algebra F K] [Algebra L K] [IsScalarTower F L K]

private theorem central_pinned {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (t : Lie.AffinePoints p.torus.toGrp K)
    (ht : ∀ i, Lie.characterValue (p.rootDatum.root i) t = 1) :
    t ≫ p.inclusion.hom.hom ∈ Subgroup.center (Lie.AffinePoints G K) := by
  have hz : t ≫ p.inclusion.hom.hom ∈ (center G).carrier _ := by
    refine (splitRootKernelCenter K G p.torus p.inclusion p.isConnectedReductive p.isSplitTorus
      p.isMaximalTorus _ _).2 ⟨t, rfl, ?_⟩
    rw [← p.isRootDatum.2.1]
    rintro _ ⟨i, rfl⟩
    have he : t ≫ (CommGroupScheme.groupHom (p.rootDatum.root i)).hom.hom = 1 := by
      let e := Gm.affinePointsEquiv (R := CommRingCat.of K)
        ((algSpec (CommRingCat.of K)).obj (Opposite.op (CommAlgCat.of K K))).hom
      exact e.injective ((ht i).trans e.map_one.symm)
    rw [characterLattice.pointCharacters_apply, he, map_one]
  apply Subgroup.mem_center_iff.mpr
  intro g
  have e := hz _ (𝟙 _) g
  rw [Category.id_comp] at e
  exact e.symm

variable {M : DiagramPinned F K} {U : LieTorusTwist M.datum (L ≃ₐ[F] L)}
  {X : Space M.group} {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- A splitting over the rational vector, with its Springer representatives
    and torus coordinates compared to the actual geometric pinning. -/
structure LiePinnedSplitting (M : DiagramPinned F K) (U : LieTorusTwist M.datum (L ≃ₐ[F] L))
    (X : Space M.group) (T : CommGroupScheme (Spec (CommRingCat.of F))) where
  torus : IsTorus T.toGrp
  coord : U.Coordinates T
  splitting : LieSplitting (Points K M.group) (extend K M.group X)
    (affinePoints T.toGrp (CommAlgCat.of F K))
  springer : ∀ (τ : K ≃ₐ[F] K) a,
    splitting.n τ * (coord.point splitting a).val * (splitting.n τ)⁻¹ =
      (coord.point splitting (U.correctPoint (galoisMap F L K τ) a)).val
  pinned : ∀ a, ∃ t : Lie.AffinePoints M.pin.toSplitPinning.torus.toGrp K,
    coord.pin splitting a = Lie.affineBaseChangeEquiv F K M.group K
      (t ≫ M.pin.toSplitPinning.inclusion.hom.hom) ∧
    ∀ χ : M.datum.X, Lie.characterValue χ t = coords _ _ U.pinned.weights a (ofAdd χ)

namespace LiePinnedSplitting

variable (P : LiePinnedSplitting M U X T)

local instance : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M.group).X.hom :=
  M.pin.isConnectedReductive.isAffineHom

/-- The common root kernel is central already in the stabilizer coordinates. -/
theorem central (a : LieLatticePoints (galoisMap F L K) K U.pinned.weights)
    (ha : ∀ i, coords _ _ U.pinned.weights a (ofAdd (M.datum.datum.root i)) = 1) :
    (P.coord.point P.splitting a).val ∈ Subgroup.center (Points K M.group) := by
  obtain ⟨t, ht, hv⟩ := P.pinned a
  have hz := central_pinned M.pin.toSplitPinning t (fun i => (hv _).trans (ha i))
  have hp : P.coord.pin P.splitting a ∈ Subgroup.center (Points K M.group) := by
    rw [ht, ← Subgroup.map_center_eq (Lie.affineBaseChangeEquiv F K M.group K)]
    exact ⟨_, hz, rfl⟩
  rw [← Subgroup.map_center_eq (MulAut.conj P.splitting.g).symm]
  exact ⟨P.coord.pin P.splitting a, hp, (MulAut.conj P.splitting.g).symm_apply_apply _⟩

variable [IsAlgClosed K]
  (d : LieOrbitFactor (Points K M.group) (extend K M.group X)
    (affinePoints T.toGrp (CommAlgCat.of F K))) (he : d.e = P.splitting.e)

/-- The matching chart with centre comparison supplied by the pinning. -/
def chart (he : d.e = P.splitting.e) :
    LieMatchingChart T U d (center_isotropy M.pin.isConnectedReductive (extend K M.group X)) :=
  P.coord.matchingChart P.splitting P.springer P.central d he _

/-- The pinned weight space has the ambient torus action read off from
    the inclusion of the root lattice. -/
theorem weightSpace_action {N : Type*} [AddCommGroup N] (B : LieAmbientRoots U N)
    (α : Q M.datum)
    {Y : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj M.group) K)}
    (hY : Y ∈ weightSpace M.pin.toSplitPinning.inclusion α.val)
    (q : LieLatticePoints (galoisMap F L K) K B.action) :
    (P.chart d he).ambientAd M.pin.isConnectedReductive B q
      (Lie.kernelBaseChangeLinearEquiv F K M.group K Y) =
    ((coords _ _ B.action q (ofAdd (B.incl α)) : Kˣ) : K) •
      Lie.kernelBaseChangeLinearEquiv F K M.group K Y := by
  refine (P.chart d he).ambientAd_weightSpace M.pin.isConnectedReductive B α
    M.pin.toSplitPinning.inclusion α.val ?_ hY q
  intro a
  obtain ⟨t, ht, hv⟩ := P.pinned a
  exact ⟨t, ht, hv α.val⟩

end LiePinnedSplitting

theorem DiagramPinned.stableToralClass_eq (M : DiagramPinned F K) (z : ToralPoint M.datum K)
    {X : Space M.group} (hX : X ∈ stableToralClass M.pin z) :
    stableToralClass M.pin z = rationalStableOrbit (extend K M.group X) := by
  ext Y
  exact StableToralClassProof.mem_iff_conjugate M.pin z hX Y

end Langlands.Endoscopy.Weighted
