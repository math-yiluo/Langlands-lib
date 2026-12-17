import Langlands.Ngo.Counting.CompactTranslation

/-! # Weighted trace formula for the twisted points of a scheme -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupoidCardinality

universe u

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  (G : CommGroupScheme (Spec (.of k))) {X : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (a : SchemeAction G.toGrp X) (χ : geometricPoints k G →* (PadicAlgCl ℓ)ˣ)

/-- The simultaneous character subspace for pullbacks by geometric translations. -/
def compactCharacterSpace (i : ℤ) :
    Submodule (PadicAlgCl ℓ) (compactGroup ℓ ((geometricBaseChange k (AlgebraicClosure k)).obj X) i) :=
  ⨅ p : geometricPoints k G,
    Module.End.eigenspace (compactTranslation ℓ k G a i p) (χ p : PadicAlgCl ℓ)

/-- A family of linear automorphisms of the actual character spaces. -/
abbrev CharacterOperators :=
  ∀ i : ℤ, compactCharacterSpace ℓ k G a χ i ≃ₗ[PadicAlgCl ℓ] compactCharacterSpace ℓ k G a χ i

/-- Each operator is the restriction of geometric Frobenius. -/
def IsCharacterFrobenius [Finite k] (F : CharacterOperators ℓ k G a χ) : Prop :=
  ∀ i v, (F i v).val = compactFrobenius ℓ X i v.val

/-- The alternating trace on the character subspaces. -/
def characterTrace (F : CharacterOperators ℓ k G a χ) : PadicAlgCl ℓ :=
  ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl ℓ) _ (F i).toLinearMap

/-- Ngô 8.1.6 in the twisted presentation, with Frobenius-invariant
component character and the order of the rational neutral group. -/
def SchemeTraceStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (a : SchemeAction G.toGrp X),
    letI := geometricAction k G a
    let c := componentProjection k G
    let σ := geometricFrobeniusOnPoints k G.toGrp
    let H := finiteTypeIdentityComponent G.toGrp
    ∃ h : IsFinite (SchemeTwists k G a),
      ∀ (κ : componentGroup k G →* (PadicAlgCl ℓ)ˣ) (hκ : ∀ p, κ (c (σ p)) = κ (c p)),
        ∃ F : CharacterOperators ℓ k G a (κ.comp c),
          IsCharacterFrobenius ℓ k G a (κ.comp c) F ∧
          (Nat.card (affinePoints H (CommAlgCat.of k k)) : PadicAlgCl ℓ) *
            weightedCard h (twistWeight σ (pointFrobenius k X)
              (geometricAction_frobenius k G a) (κ.comp c) hκ) =
            characterTrace ℓ k G a (κ.comp c) F

end Langlands.Ngo.Counting
