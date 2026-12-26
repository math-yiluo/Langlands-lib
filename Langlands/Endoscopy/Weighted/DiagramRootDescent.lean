import Langlands.Endoscopy.Weighted.DiagramMatchingGalois
import Langlands.GroupScheme.Torus.SplitPartGaloisCharacter

/-! # Descending the quotient torus chart through a splitting field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard LieTorusTwist
open scoped _root_.CategoryTheory.MonObj

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace DiagramRootChart

variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra F L] [Algebra F K]
  [Algebra L K] [IsScalarTower F L K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  (h : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp)

/-- Scalar extension on quotient characters, inverted using splitting over `L`. -/
def extendCharacters (K : Type) [Field K] [Algebra F K] [Algebra L K] [IsScalarTower F L K]
    (h : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp) :
    characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S) ≃+
      characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S) :=
  (AddEquiv.ofBijective (characterLattice.baseChange (algebraBaseMap L K) _)
    (h.characterLattice_baseChange_bijective (algebraBaseMap L K) _)).trans
      (characterTowerEquiv F L K S).symm.toAddEquiv

variable [IsGalois F L]

theorem extendCharacters_galois (σ : K ≃ₐ[F] K)
    (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S)) :
    extendCharacters K h (characterLattice.galoisRepresentation F L S (galoisMap F L K σ) χ) =
      characterLattice.galoisRepresentation F K S σ (extendCharacters K h χ) :=
  characterLattice.towerExtension_restrictNormal σ χ

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G} (R : DiagramRootChart C K S)

include h in
/-- The quotient characters detect the entire action on the fixed lattice,
including its central directions. -/
theorem act_eq_of_restrict_eq {σ τ : K ≃ₐ[F] K}
    (e : galoisMap F L K σ = galoisMap F L K τ) : R.act σ = R.act τ := by
  apply LinearMap.ext
  intro y
  apply C.inj_g
  apply DiagramIsogeny.π_injOn_fixed T
  · exact (C.fixed _).mp ⟨_, rfl⟩
  · exact (C.fixed _).mp ⟨_, rfl⟩
  apply D'.datum.flip.toPerfPair.injective
  apply LinearMap.ext
  intro χ
  change D'.datum.toLinearMap χ _ = D'.datum.toLinearMap χ _
  have hσ := R.dual σ⁻¹ χ y
  have hτ := R.dual τ⁻¹ χ y
  rw [inv_inv] at hσ hτ
  obtain ⟨ψ, hψ⟩ := (extendCharacters K h).surjective (R.coord χ)
  rw [← hσ, ← hτ, ← hψ, ← extendCharacters_galois, ← extendCharacters_galois,
    map_inv (galoisMap F L K) σ, map_inv (galoisMap F L K) τ, e]

variable [IsGalois F K]

/-- The induced action of the Galois group of the splitting field. -/
def restrictedAction (h : IsSplitTorus
    ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp) :
    Representation ℤ (L ≃ₐ[F] L) G.Y := by
  let hs := DiagramPinned.restriction_surjective F L K
  refine ⟨⟨fun σ => R.act (Function.surjInv hs σ), ?_⟩, ?_⟩
  · rw [← map_one R.act]
    exact R.act_eq_of_restrict_eq h ((Function.surjInv_eq hs 1).trans (map_one _).symm)
  · intro σ τ
    rw [← map_mul]
    apply R.act_eq_of_restrict_eq h
    rw [map_mul, Function.surjInv_eq hs, Function.surjInv_eq hs, Function.surjInv_eq hs]

theorem restrictedAction_apply (σ : K ≃ₐ[F] K) :
    R.restrictedAction h (galoisMap F L K σ) = R.act σ :=
  R.act_eq_of_restrict_eq h (Function.surjInv_eq
    (DiagramPinned.restriction_surjective F L K) _)

/-- Descend the geometric chart without choosing a new identification of
the fixed lattice or an action on it. -/
def descend (h : IsSplitTorus
    ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp) :
    DiagramRootChart C L S where
  coord := R.coord.trans (extendCharacters K h).symm
  act := R.restrictedAction h
  dual := by
    intro σ χ y
    obtain ⟨τ, rfl⟩ := DiagramPinned.restriction_surjective F L K σ
    change D'.datum.toLinearMap (R.coord.symm (extendCharacters K h
      (characterLattice.galoisRepresentation F L S (galoisMap F L K τ)
        ((extendCharacters K h).symm (R.coord χ))))) (T.π (C.g y)) = _
    rw [extendCharacters_galois, AddEquiv.apply_symm_apply, ← map_inv, restrictedAction_apply]
    exact R.dual τ χ y
  norms := R.norms
  period := R.period

theorem descend_coord (χ : D'.X) :
    extendCharacters K h ((R.descend h).coord χ) = R.coord χ :=
  AddEquiv.apply_symm_apply _ _

theorem descend_act (σ : K ≃ₐ[F] K) :
    (R.descend h).act (galoisMap F L K σ) = R.act σ :=
  R.restrictedAction_apply h σ

end DiagramRootChart
end Langlands.Endoscopy.Weighted
