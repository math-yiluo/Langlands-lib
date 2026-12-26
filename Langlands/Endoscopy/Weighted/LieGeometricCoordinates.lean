import Langlands.Endoscopy.Weighted.LiePinnedAction
import Langlands.Endoscopy.Weighted.LiePinnedCoordinates
import Langlands.Endoscopy.Weighted.DiagramStandardLevi

/-! # Finite Lie torus coordinates from geometric Weyl comparisons -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open LieTorusTwist TorusPointsTensorGalois GeometricLie RationalLie StableOrbit
open LieLatticePoints Multiplicative
open scoped _root_.CategoryTheory.MonObj

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  (M : DiagramPinned F K) (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- A geometric identification of a centralizer torus with the torus of the
pinning, with a Weyl comparison for each absolute Galois element. -/
structure LieGeometricCoordinates where
  ident : M.datum.Y ≃+ cocharacterLattice (baseChanged F K T)
  weyl : ∀ σ : K ≃ₐ[F] K, ∃ w : M.datum.datum.weylGroup, ∀ y,
    ident ((w.val * (pinningStar M.pin σ).val).coweightEquiv y) =
      cocharacterLattice.galoisRepresentation F K T σ⁻¹ (ident y)

namespace LieGeometricCoordinates

variable {M T} (A : LieGeometricCoordinates M T)
  {L : Type} [Field L] [Algebra F L] [Algebra L K] [IsScalarTower F L K]
  (h : IsSplitTorus (baseChanged F L T).toGrp)

/-- Descend the identification by inverse extension on cocharacters. -/
def finiteIdent : M.datum.Y ≃+ cocharacterLattice (baseChanged F L T) :=
  A.ident.trans (AddEquiv.ofBijective (cocharacterLattice.towerExtension F L K T)
    (cocharacterLattice.towerExtension_bijective F L K T h)).symm

theorem extend_ident (y : M.datum.Y) :
    cocharacterLattice.towerExtension F L K T (A.finiteIdent h y) = A.ident y :=
  (AddEquiv.ofBijective (cocharacterLattice.towerExtension F L K T)
    (cocharacterLattice.towerExtension_bijective F L K T h)).apply_symm_apply _

variable [IsGalois F K] [IsGalois F L]
  (hp : IsSplitTorus (baseChanged F L M.pin.torus).toGrp)

private theorem finite_weyl (σ : L ≃ₐ[F] L) :
    ∃ w : M.datum.datum.weylGroup, ∀ y,
      A.finiteIdent h ((w.val * (M.twist hp).pin σ).coweightEquiv y) =
        cocharacterLattice.galoisRepresentation F L T σ⁻¹ (A.finiteIdent h y) := by
  obtain ⟨τ, rfl⟩ := DiagramPinned.restriction_surjective F L K σ
  obtain ⟨w, hw⟩ := A.weyl τ
  refine ⟨w, fun y => ?_⟩
  apply (cocharacterLattice.towerExtension_bijective F L K T h).injective
  rw [extend_ident, M.twist_pin, ← map_inv (galoisMap F L K),
    cocharacterLattice.towerExtension_galois F L K T h (galoisMap F L K τ⁻¹) τ⁻¹
      (fun a => ((τ⁻¹).restrictNormal_commutes L a).symm), extend_ident]
  exact hw y

private def transport (σ : L ≃ₐ[F] L) : M.datum.datum.Aut :=
  (A.finite_weyl h hp σ).choose.val * (M.twist hp).pin σ

private theorem transport_apply (σ : L ≃ₐ[F] L) (y : M.datum.Y) :
    A.finiteIdent h ((A.transport h hp σ).coweightEquiv y) =
      cocharacterLattice.galoisRepresentation F L T σ⁻¹ (A.finiteIdent h y) :=
  (A.finite_weyl h hp σ).choose_spec y

private def induced {D : Nonstandard.BasedDatum.{0,0,0}} {Γ N : Type}
    [Group Γ] [AddCommGroup N] (ρ : Representation ℤ Γ N) (e : D.Y ≃+ N)
    (u : Γ → D.datum.Aut)
    (hu : ∀ σ y, e ((u σ).coweightEquiv y) = ρ σ⁻¹ (e y)) :
    Γ →* D.datum.Aut where
  toFun := u
  map_one' := by
    apply RootPairing.Equiv.coweightHom_injective D.datum
    apply MulOpposite.unop_injective
    apply LinearEquiv.ext
    intro y
    apply e.injective
    change e ((u 1).coweightEquiv y) = e y
    rw [hu, inv_one, map_one, Module.End.one_apply]
  map_mul' σ τ := by
    apply RootPairing.Equiv.coweightHom_injective D.datum
    apply MulOpposite.unop_injective
    apply LinearEquiv.ext
    intro y
    apply e.injective
    change e ((u (σ * τ)).coweightEquiv y) = e ((u τ).coweightEquiv ((u σ).coweightEquiv y))
    rw [hu, hu, hu, mul_inv_rev, map_mul, Module.End.mul_apply]

/-- The Weyl-corrected automorphisms multiply because their action on
cocharacters is the actual inverse Galois action. -/
def twist : LieTorusTwist M.datum (L ≃ₐ[F] L) where
  pin := (M.twist hp).pin
  torus := induced (D := M.datum) (cocharacterLattice.galoisRepresentation F L T)
    (A.finiteIdent h) (A.transport h hp) (A.transport_apply h hp)
  weyl σ := ⟨(A.finite_weyl h hp σ).choose, rfl⟩

theorem pin (τ : K ≃ₐ[F] K) :
    (A.twist h hp).pin (galoisMap F L K τ) = (pinningStar M.pin τ).val :=
  M.twist_pin hp τ

/-- Coordinates for the Lie orbit factor on the common splitting field. -/
def coordinates : (A.twist h hp).Coordinates T where
  split := h
  ident := A.finiteIdent h
  transport σ y := by
    change A.finiteIdent h ((A.transport h hp σ⁻¹).coweightEquiv y) =
      cocharacterLattice.galoisRepresentation F L T σ (A.finiteIdent h y)
    rw [transport_apply, inv_inv]

theorem extend_coordinates :
    extendIdentification T (A.coordinates h hp).split (A.coordinates h hp).ident K = A.ident := by
  exact AddEquiv.ext (A.extend_ident h)

/-- Build the pinned splitting from the geometric point comparison in a
rational chamber. -/
def splitting {x : Space M.group} (hc : M.RationalChamber) (ht : IsTorus T.toGrp)
    (p : LieSplitting (Points K M.group) (extend K M.group x)
      (affinePoints T.toGrp (CommAlgCat.of F K)))
    (hv : ∀ a, ∃ t : Lie.AffinePoints M.pin.toSplitPinning.torus.toGrp K,
      (A.coordinates h hp).pin p a =
        Lie.affineBaseChangeEquiv F K M.group K (t ≫ M.pin.toSplitPinning.inclusion.hom.hom) ∧
      ∀ χ : M.datum.X, Lie.characterValue χ t =
        coords _ _ (A.twist h hp).pinned.weights a (ofAdd χ)) :
    LiePinnedSplitting M (A.twist h hp) x T :=
  LiePinnedSplitting.ofPinned ht (A.coordinates h hp) p (by
    intro τ χ
    rw [pin, ← hc τ]
    rfl) hv

end LieGeometricCoordinates
end Langlands.Endoscopy.Weighted
