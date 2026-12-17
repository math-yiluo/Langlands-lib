import Langlands.Ngo.Counting.DegreeTwists
import Langlands.Ngo.Counting.SchemeTrace

/-! # Traces of powers on the compactly supported character spaces -/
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

/-- Alternating trace of the `n`-th powers of a single family of operators. -/
def degreeCharacterTrace (F : CharacterOperators ℓ k G a χ) (n : ℕ) : PadicAlgCl ℓ :=
  ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl ℓ) _ ((F i).toLinearMap ^ n)

/-- Ngô 8.1.6 over all finite extensions of the base field, with one
invariant component character and geometric Frobenius over the base. -/
def DegreeSchemeStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (a : SchemeAction G.toGrp X),
    letI := geometricAction k G a
    let c := componentProjection k G
    let σ := geometricFrobeniusOnPoints k G.toGrp
    ∃ hf : ∀ n : ℕ, 0 < n → IsFinite (DegreeTwists k G a n),
      ∀ (κ : componentGroup k G →* (PadicAlgCl ℓ)ˣ) (hκ : ∀ p, κ (c (σ p)) = κ (c p)),
        ∃ F : CharacterOperators ℓ k G a (κ.comp c),
          IsCharacterFrobenius ℓ k G a (κ.comp c) F ∧
          ∀ (n : ℕ) (hn : 0 < n),
            degreeMass k G a (κ.comp c) hκ n (hf n hn) =
              degreeCharacterTrace ℓ k G a (κ.comp c) F n

end Langlands.Ngo.Counting
