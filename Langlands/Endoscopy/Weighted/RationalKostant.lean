import Langlands.Endoscopy.Weighted.KostantGalois
import Langlands.Endoscopy.Weighted.KostantLevi
import Langlands.Endoscopy.Weighted.KostantNormalization
import Langlands.Endoscopy.Weighted.GeometricLie
import Langlands.Endoscopy.Weighted.RegularParameter

/-! # Rational Kostant representatives of regular Levi parameters -/

noncomputable section
universe u v

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open scoped GeometricLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

namespace RationalKostant

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
    {D : BasedDatum} {S : Set D.I}
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]

local instance affineBaseChange : IsAffineHom ((GroupScheme.baseChange
    (algebraBaseMap F (SeparableClosure F))).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F (SeparableClosure F)))
  infer_instance

variable [LocallyOfFiniteType M.X.hom] (π : UnramifiedQuotient F Γ)
    (ρ : Γ →* D.datum.Aut) (P : GaloisPinningData F (SeparableClosure F) M)
    (L : LeviCoordinates P.toSplitPinning D S)

local notation "K" => SeparableClosure F

/-- The pinning descends and the ordinary action matches the specified
finite action on the full character lattice, with any endoscopic twist included. -/
structure Compatible : Prop where
  pinned (σ : Gal(K/F)) : KostantGalois.PreservesPinning σ P
  action (σ : Gal(K/F)) (χ : D.X) :
    (P.galoisAction σ).weightEquiv (L.weight χ) = L.weight ((ρ (π.proj σ)).weightEquiv χ)

/-- If the endoscopic action is given by a Weyl twist, the compatibility
equation uses that twist on the left of the original action. -/
theorem twist_iff (ρ' : Γ →* D.datum.Aut) (w : Γ → D.X ≃ₗ[ℤ] D.X)
    (hw : ∀ a, (ρ' a).weightEquiv = w a * (ρ a).weightEquiv) :
    Compatible π ρ' P L ↔ (∀ σ, KostantGalois.PreservesPinning σ P) ∧
      ∀ (σ : Gal(K/F)) (χ : D.X), (P.galoisAction σ).weightEquiv (L.weight χ) =
        L.weight (w (π.proj σ) ((ρ (π.proj σ)).weightEquiv χ)) := by
  constructor
  · intro h
    refine ⟨h.pinned, fun σ χ => ?_⟩
    rw [h.action, hw]
    rfl
  · rintro ⟨hp, ha⟩
    refine ⟨hp, fun σ χ => ?_⟩
    rw [ha, hw]
    rfl

/-- A rational base point with the actual coefficient chart and a conjugator
from the rational element to the specified toral vector over the separable closure. -/
def Represents [IsAffineHom P.torus.toGrp.X.hom]
    (y : RationalLie.Space M) (X : ToralPoint D K) : Prop :=
  ∃ z : RegularCartan P.toSplitPinning, z.x = L.coordinates X ∧
    IsUnit (z.x (rootDiscriminant K P.toSplitPinning.rootDatum).val) ∧
    ∃ C : KostantChart (Gal(K/F)) (GeometricLie.Points K M) (Additive (lieKernel M K)) z,
      C.group = (Lie.affineBaseChangeEquiv F K M K).symm ∧
      C.lie = (Lie.kernelBaseChangeLinearEquiv F K M K).symm.toEquiv ∧
      IsKostantValue P.toSplitPinning z.vector (C.lie (GeometricLie.extend K M y).val) ∧
      (∀ σ : Gal(K/F), ∃ z' : RegularCartan P.toSplitPinning,
        C.lie (σ • C.lie.symm z.vector) = z'.vector ∧
        z'.x = L.coordinates (changePoint (ρ (π.proj σ)).weightEquiv (galoisValues σ) X)) ∧
      ∃ g : GeometricLie.Points K M,
        adjoint M K g (GeometricLie.extend K M y).val = Lie.targetMapLinear P.inclusion K
          (Lie.kernelBaseChangeLinearEquiv F K P.torus.toGrp K (Additive.ofMul z.ξ)) ∧
        g⁻¹ • C.lie.symm z.vector = (GeometricLie.extend K M y).val

end RationalKostant

/-- Each regular rational parameter has a unique rational Kostant representative,
common to all toral vectors in its orbit. -/
def RationalKostantStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    (π : UnramifiedQuotient F Γ) (ρ : Γ →* D.datum.Aut) (S : Set D.I)
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] (P : GaloisPinningData F (SeparableClosure F) M)
    [IsAffineHom P.torus.toGrp.X.hom] (L : LeviCoordinates P.toSplitPinning D S) : Prop :=
  RationalKostant.Compatible π ρ P L → GoodCharacteristic (SeparableClosure F) P.base →
    ∀ b : RegularParameter π ρ S, ∃! y : RationalLie.Space M,
      ∀ X, toralOrbit S X = b.val → RationalKostant.Represents π ρ P L y X

end Langlands.Endoscopy.Weighted
