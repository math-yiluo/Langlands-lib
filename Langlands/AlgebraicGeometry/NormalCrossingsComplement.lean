import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Basic.Complex.Basic

/-! # Complements of strict normal crossings divisors and smooth compactifications

`IsStrictNormalCrossingsComplement j` says that the morphism `j : X ⟶ R` of complex schemes is
an open immersion whose image is the complement of a strict normal crossings divisor (Stacks
Project, Definition 41.21.1, Tag 0BI9; Kollár, *Resolution of singularities – Seattle lecture*,
arXiv:math/0508332v3, Definition 24), written in Zariski-local étale coordinates.
`SmoothAffineNormalCrossingsCompactificationStatement` is the existence of such a smooth proper
compactification for every smooth affine complex scheme, a consequence of Hironaka's resolution
of singularities (Kollár, loc. cit., Theorems 35 and 36). This file states it and does not
prove it. -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

/-- An open immersion `j : X ⟶ R` of complex schemes whose image is the complement of a
strict normal crossings divisor, in Zariski-local étale coordinates: every point of `R` has an
open neighbourhood `W` with functions `v₁, …, vₙ` on `W` defining an étale morphism
`W ⟶ 𝔸ⁿ_ℂ`, and a set `s` of coordinate indices such that the part of `X` inside `W` is the
locus where the product of the `vᵢ` with `i ∈ s` is invertible. -/
def IsStrictNormalCrossingsComplement {X R : Over (Spec (.of ℂ))} (j : X ⟶ R) : Prop :=
  ∃ _ : IsOpenImmersion j.left,
    ∀ r : R.left, ∃ (W : R.left.Opens) (_ : r ∈ W) (n : ℕ) (v : Fin n → Γ(W.toScheme, ⊤))
      (s : Finset (Fin n)),
      Etale (AffineSpace.homOfVector (W.ι ≫ R.hom) v) ∧
        W.ι ⁻¹ᵁ j.left.opensRange = W.toScheme.basicOpen (∏ i ∈ s, v i)

/-- Smooth compactifications with strict normal crossings boundary, a consequence of
Hironaka's resolution of singularities: every smooth affine scheme over `ℂ` has an open
immersion into a smooth proper scheme over `ℂ` whose image is the complement of a strict normal
crossings divisor. -/
def SmoothAffineNormalCrossingsCompactificationStatement : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [Smooth X.hom] [IsAffine X.left],
    ∃ (R : Over (Spec (.of ℂ))) (_ : Smooth R.hom) (_ : IsProper R.hom) (j : X ⟶ R),
      IsStrictNormalCrossingsComplement j

end Langlands.AlgebraicGeometry
