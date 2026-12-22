import Langlands.Ngo.Support.CharacterAverage
import Langlands.Ngo.Support.StalkProductAction

/-! # A single character retract compatible with the free actions on the fibres -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open Langlands.Geometry.Perverse
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

/-- At every point with a finite free exterior action on the total stalk,
commutation for the lifts and the character values implies that the two
retract maps induce a compatible finite free action on the summand. For
the trivial character only the lifts need to be checked. -/
def FreeCharacterStalks (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] (S : Over (Spec (.of K)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    {Γ : Type v} [CommGroup Γ] (κ : Γ →* (PadicAlgCl ℓ)ˣ)
    {A B : Db ℓ S.left} (φ : Γ → End A) (r : Retract B A) : Prop :=
  ∀ (x : S.left) (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [Module.Finite (PadicAlgCl ℓ) V],
    let F := PadicAlgCl ℓ
    let R := ExteriorAlgebra F V
    let H := stalkTotal ℓ A x
    ∀ [Module R H] [IsScalarTower F R H] [Module.Finite F H] [Module.Free R H],
      (∀ g, CommutesWithGenerators V (stalkTotalMap ℓ x (φ g).asHom)) →
      (κ = 1 ∨ ∀ g, CommutesWithGenerators V
        (stalkTotalMap ℓ x (supportScalar ℓ S A (κ g).val))) →
      FreeInducedAction V (stalkTotalMap ℓ x r.i) (stalkTotalMap ℓ x r.r)

/-- The same retract realizes the character on perverse and top ordinary
cohomology and carries all the induced free actions. -/
def CharacterStalkStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)], IsFiniteOrGeometric K →
  ∀ (S : Over (Spec (.of K))) [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
    [IsSeparated S.hom] [TopologicalSpace.NoetherianSpace S.left] (h : HasMiddleCut ℓ S.left 0)
    (Γ : Type v) [CommGroup Γ] [Fintype Γ] (κ : Γ →* (PadicAlgCl ℓ)ˣ)
    (A : Db ℓ S.left) (d : ℕ) (φ : Γ → End A)
    (ρ : ∀ n, Γ →* End ((perverseCohomology ℓ S.left h n).obj A))
    (τ : Γ →* End ((ordinary ℓ S.left (2 * (d : ℤ))).obj A)),
    (∀ n g, (perverseCohomology ℓ S.left h n).mapEnd A (φ g) = ρ n g) →
    (∀ g, (ordinary ℓ S.left (2 * (d : ℤ))).mapEnd A (φ g) = τ g) →
    ∃ (B : Db ℓ S.left) (r : Retract B A),
      CharacterRealization ℓ S h κ A B d ρ τ ∧ FreeCharacterStalks ℓ S κ φ r

end Langlands.Ngo.Support
