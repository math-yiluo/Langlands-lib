import Langlands.Endoscopy.Transfer.SpectralCriterion
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Elliptic character comparison for the spherical spectral criterion -/

noncomputable section
namespace Langlands.Endoscopy.Transfer.Spherical
open SimultaneousTransfer
open scoped ComplexInnerProductSpace
universe u v w x y z t s

/-- Orthogonal coordinates for the unramified elliptic lines. `usual` and `triplet`
are the two families to be compared. `realize` evaluates elliptic distributions
on the source quotient. The two spherical restrictions kill the orthogonal complement. -/
structure EllipticFamily {X : Type x} [AddCommGroup X] [Module ℂ X] [One X]
    (P : Tests.{u,u}) (l r : X →ₗ[ℂ] P.Test) (V : Type v)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (I : Type w) (Γ : Type z) [Group Γ] where
  realize : V →ₗ[ℂ] (P.Q →ₗ[ℂ] ℂ)
  triplet : I → V
  usual : I → V
  act : Γ →* Module.End ℂ V
  weight : I → Γ →* ℂˣ
  distinct : Function.Injective weight
  eigen : ∀ i g, act g (triplet i) = (weight i g : ℂ) • triplet i
  equivariant : ∀ i g, act g (usual i) = (weight i g : ℂ) • usual i
  coordinate : ∀ i g v, ⟪triplet i, act g v⟫ = (weight i g : ℂ) * ⟪triplet i, v⟫
  off : ∀ v, (∀ i, ⟪triplet i, v⟫ = 0) →
    restrict P l (realize v) = 0 ∧ restrict P r (realize v) = 0
  nonzero : ∀ i, restrict P l (realize (triplet i)) 1 ≠ 0

/-- The scalar and orthogonal part of the elliptic comparison, and its application
to toral and ramified generators of the stable elliptic spectrum. -/
def EllipticComparisonStatement : Prop :=
  ∀ {X : Type x} [AddCommGroup X] [Module ℂ X] [One X]
    (P : Tests.{u,u}) (l r : X →ₗ[ℂ] P.Test) (V : Type v)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (I : Type w) (Γ : Type z) [Group Γ]
    (L : EllipticFamily P l r V I Γ),
    (∀ i, ∃! c : ℂ, ∀ j, ⟪L.triplet j, L.usual i - c • L.triplet i⟫ = 0) ∧
    (∀ i, L.usual i = L.triplet i ↔
      restrict P l (L.realize (L.usual i)) 1 = restrict P l (L.realize (L.triplet i)) 1 ∧
      ‖L.usual i‖ = ‖L.triplet i‖) ∧
    ((∀ i, restrict P l (L.realize (L.usual i)) 1 = restrict P l (L.realize (L.triplet i)) 1) →
      (∀ i, ‖L.usual i‖ = ‖L.triplet i‖) →
      ∀ {Y : Type y} [AddCommGroup Y] [Module ℂ Y] (Q : Tests.{u,u})
        (T : P.Q →ₗ[ℂ] Q.Q) (a : Y →ₗ[ℂ] Q.Test)
        (C : Type t) [CommRing C] [Algebra ℂ C] (i : X →ₗ[ℂ] C) (j : Y →ₗ[ℂ] C)
        (J : Type s) (ι : J → I) (d : J → Q.Q →ₗ[ℂ] ℂ) (e : J → C →ₗ[ℂ] ℂ),
      (∀ b, (d b).comp T = L.realize (L.usual (ι b))) →
      (∀ b, restrict Q a (d b) = (e b).comp j) →
      (∀ b, restrict P l (L.realize (L.triplet (ι b))) = (e b).comp i ∧
        restrict P r (L.realize (L.triplet (ι b))) = (e b).comp i) →
      ∀ f ∈ Submodule.span ℂ (Set.range d ∪ {h : Q.Q →ₗ[ℂ] ℂ | restrict Q a h = 0 ∧
        ∃ v, h.comp T = L.realize v ∧ ∀ b, ⟪L.usual b, v⟫ = 0}),
        Commutes (P := P) (Q := Q) T l r a i j f)

end Langlands.Endoscopy.Transfer.Spherical
