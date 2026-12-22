import Langlands.Ngo.Support.SameCharacterSupport

/-! # Realizing a common character summand by averaging and correction -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

/-- Average of chosen lifts. The maps `φ g` need only act as a group on
the required cohomology objects. -/
def characterAverage (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] (S : Over (Spec (.of K)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    {Γ : Type v} [CommGroup Γ] [Fintype Γ] (κ : Γ →* (PadicAlgCl ℓ)ˣ)
    {A : Db ℓ S.left} (φ : Γ → End A) : End A :=
  ∑ g, End.of (supportScalar ℓ S A
    ((Fintype.card Γ : PadicAlgCl ℓ)⁻¹ * (κ g).val⁻¹)) * φ g

/-- A common family of derived lifts of the actions on perverse cohomology
and on top ordinary cohomology realizes the same character in both. -/
def CharacterAverageStatement : Prop :=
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
    let e := characterAverage ℓ S κ φ
    ∃ (B : Db ℓ S.left) (r : Retract B A) (m : ℕ),
      End.of (r.r ≫ r.i) = 1 - (1 - e ^ (m + 1)) ^ (m + 1) ∧
      CharacterRealization ℓ S h κ A B d ρ τ

end Langlands.Ngo.Support
