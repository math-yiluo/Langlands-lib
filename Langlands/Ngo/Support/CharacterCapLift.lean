import Langlands.Ngo.Support.RetractCapLift
import Langlands.Ngo.Nonstandard.EquivariantCaps

/-! # Local generators on a fixed character summand -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj DirectSum
open Langlands.Geometry.Perverse Langlands.Ngo.Nonstandard

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

set_option maxHeartbeats 600000

/-- Add the character values to the family of commuting operators. A free
stalk action with equivariant lifts for this enlarged family restricts to
one free action on the character piece for all exact support sums. -/
def CharacterCapLiftStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)], IsFiniteOrGeometric K →
  ∀ (S G : Over (Spec (.of K)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [TopologicalSpace.NoetherianSpace S.left]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    (g : G ⟶ S) (A C : Db ℓ S.left) (r : Retract C A)
    (Γ : Type v) [CommGroup Γ] (κ : Γ →* (PadicAlgCl ℓ)ˣ) (φ : Γ → End A),
    FreeCharacterStalks ℓ S κ φ r →
    let U := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g
    ∀ b : U.obj A ⟶ U.obj A, (∀ t, b ≫ U.map (φ t).asHom = U.map (φ t).asHom ≫ b) →
    let ψ : Γ ⊕ Γ → End A := Sum.elim φ (fun t => End.of (supportScalar ℓ S A (κ t).val))
    (∀ t, b ≫ U.map (ψ t).asHom = U.map (ψ t).asHom ≫ b) ∧
    ∀ (x : S.left) (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
      [Module.Finite (PadicAlgCl ℓ) V],
      let F := PadicAlgCl ℓ
      let E := ExteriorAlgebra F V
      let H := stalkTotal ℓ A x
      let T := stalkTotal ℓ C x
      ∀ [Module E H] [IsScalarTower F E H] [Module.Finite F H] [Module.Free E H],
        HasEquivariantCaps ℓ ψ x V →
        Module.Finite F T ∧ ∃ _ : Module E T, IsScalarTower F E T ∧ Module.Free E T ∧
          (∀ (a : E) (z : T), stalkTotalMap ℓ x r.i (a • z) = a • stalkTotalMap ℓ x r.i z) ∧
          (∀ (a : E) (z : H), stalkTotalMap ℓ x r.r (a • z) = a • stalkTotalMap ℓ x r.r z) ∧
          ∀ (I : Type w) (Z : I → Set S.left) (P : ℤ → Heart ℓ S.left) (B : I → ℤ → Heart ℓ S.left),
            Function.Injective Z → (∀ t n, ExactSupportSum ℓ (Z t) (B t n)) →
            SupportCapLift ℓ C P B x V

end Langlands.Ngo.Support
