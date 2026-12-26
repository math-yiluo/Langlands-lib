import Langlands.Endoscopy.Weighted.DiagramRootDescent
import Langlands.Endoscopy.Weighted.LieGeometricCoordinates
import Langlands.Endoscopy.Weighted.DiagramPinnedTransport
import Langlands.GroupScheme.SimplyConnected.SpecialLinearTitsCocycleRestriction
import Langlands.GroupScheme.Reductive.TitsKernelIndexData

/-! # The matching morphism and ambient action on a common splitting field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard LieTorusTwist StarActionFiniteStage DiagramParameter
open scoped _root_.CategoryTheory.MonObj

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {F L K : Type} [Field F] [NormedField L] [Field K]
  [Algebra F L] [Algebra F K] [Algebra L K] [IsScalarTower F L K]
  {T₀ S W : CommGroupScheme (Spec (CommRingCat.of F))}

private theorem pairing_map (hS : IsSplitTorus
    ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp)
    (f : T₀ ⟶ S) (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S))
    (y : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T₀)) :
    latticePairing _ (DiagramRootChart.extendCharacters K hS χ)
      (cocharacterLattice.towerExtension F L K T₀ y ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map f) =
    latticePairing _ χ (y ≫ (CommGroupScheme.baseChange (algebraBaseMap F L)).map f) := by
  rw [← latticePairing_precomp, ← latticePairing_precomp]
  have e := cocharacterLattice.pairing_towerExtension F L K T₀
    ((CommGroupScheme.baseChange (algebraBaseMap F L)).map f ≫ χ) y
  rw [towerCharacterOf_precomp] at e
  exact e

variable [IsGalois F K] [IsGalois F L]
  (hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp)

section
variable {D D' A B H G : BasedDatum.{0,0,0}} {M : DiagramPinned F K}
  {T : DiagramTorusMaps D D' M.datum A B} {P : DiagramRootTable T}
  {C : DiagramAmbient P H G} (R : DiagramRootChart C K S)
  (Z : LieGeometricCoordinates M T₀)
  (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T₀).toGrp)
  (hp : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj M.pin.torus).toGrp)

/-- Descend the matching of the covering and quotient tori, retaining the
original morphism over the base field. -/
def DiagramRootChart.matching (f : T₀ ⟶ S)
    (hf : ∀ χ y, latticePairing _ (R.coord χ)
      (Z.ident y ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f) =
      D'.datum.toLinearMap χ (T.π (T.f y))) :
    DiagramMatchingTori (R.descend hS) (Z.coordinates hT hp) where
  f := f
  pairing χ y := by
    have e := pairing_map (K := K) hS f ((R.descend hS).coord χ) (Z.finiteIdent hT y)
    rw [descend_coord, LieGeometricCoordinates.extend_ident, hf] at e
    exact e.symm

end

namespace DiagramLieData

variable {m a h b g : DiagramPinned F K} (X : DiagramLieData m a h b g)

/-- Realization of a compatible absolute diagram transport on the
cocharacters of an ambient torus. -/
structure AbsoluteTransport (R : DiagramRootChart X.C K S)
    (W : CommGroupScheme (Spec (CommRingCat.of F))) where
  ident : X.D.Y ≃+ cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj W)
  ambient : (K ≃ₐ[F] K) →* X.D.datum.Aut
  action : ∀ σ y, ident ((ambient σ).coweightEquiv y) =
    cocharacterLattice.galoisRepresentation F K W σ⁻¹ (ident y)
  compatible : ∀ τ : K ≃ₐ[F] K, ∃ r : DiagramTransport X.C
    (pinningStar a.pin τ).val (pinningStar b.pin τ).val (pinningStar m.pin τ).val
    (pinningStar h.pin τ).val (pinningStar g.pin τ).val,
    ∀ y, r.lift y = (ambient τ).coweightEquiv.symm y
  fixed : ∀ σ z, (ambient σ).coweightEquiv.symm (X.C.g z) = X.C.g (R.act σ z)

namespace AbsoluteTransport

variable {X} {R : DiagramRootChart X.C K S} (V : X.AbsoluteTransport R W)
  (hW : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj W).toGrp)

omit [IsGalois F K] in
include hW in
private theorem kernel : (galoisMap F L K).ker ≤ V.ambient.ker := by
  intro τ hτ
  have e : galoisMap F L K τ⁻¹ = 1 := by rw [map_inv, MonoidHom.mem_ker.mp hτ, inv_one]
  apply MonoidHom.mem_ker.mpr
  apply RootPairing.Equiv.coweightHom_injective X.D.datum
  apply MulOpposite.unop_injective
  apply LinearEquiv.ext
  intro y
  apply V.ident.injective
  change V.ident ((V.ambient τ).coweightEquiv y) = V.ident y
  rw [V.action]
  obtain ⟨z, hz⟩ := (cocharacterLattice.towerExtension_bijective F L K W hW).surjective (V.ident y)
  rw [← hz, ← cocharacterLattice.towerExtension_galois F L K W hW
    (galoisMap F L K τ⁻¹) τ⁻¹ (fun a => ((τ⁻¹).restrictNormal_commutes L a).symm),
    e, map_one, Module.End.one_apply]

def finiteAction : (L ≃ₐ[F] L) →* X.D.datum.Aut :=
  (galoisMap F L K).liftOfRightInverseAux _
    (Function.rightInverse_surjInv (DiagramPinned.restriction_surjective F L K))
    V.ambient (V.kernel hW)

theorem restrict (τ : K ≃ₐ[F] K) :
    V.finiteAction hW (galoisMap F L K τ) = V.ambient τ :=
  MonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ _

/-- Use the same ambient lift in the finite chart and all absolute
comparisons with the five pinned actions. -/
def pinned : X.PinnedTransport (R.descend hS) where
  ambient := V.finiteAction hW
  compatible τ := by
    rw [V.restrict]
    exact V.compatible τ
  fixed σ z := by
    obtain ⟨τ, rfl⟩ := DiagramPinned.restriction_surjective F L K σ
    rw [V.restrict, R.descend_act]
    exact V.fixed τ z

theorem parameter (s : X.D.Y →+ Additive ℂˣ)
    (hs : ∀ τ i, i ∈ X.D.simple → s (orbitSum (D := X.D) X.T.θ i) =
      s ((V.ambient τ).coweightEquiv.symm (orbitSum (D := X.D) X.T.θ i)))
    (σ : L ≃ₐ[F] L) (i : X.D.I) (hi : i ∈ X.D.simple) :
    s (orbitSum (D := X.D) X.T.θ i) =
      s (((V.pinned hS hW).ambient σ).coweightEquiv.symm (orbitSum (D := X.D) X.T.θ i)) := by
  obtain ⟨τ, rfl⟩ := DiagramPinned.restriction_surjective F L K σ
  simp only [pinned, restrict]
  exact hs τ i hi

end AbsoluteTransport
end DiagramLieData
end Langlands.Endoscopy.Weighted
