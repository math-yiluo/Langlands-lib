import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.GaloisTransportEmbedding
import Langlands.Correspondence.Laumon.PlaceCompletionDatumComparison

/-!
# Double cosets of the decomposition group and the points of a finite cover above a point

Let `f : Y → X` be a finite morphism of smooth integral curves over a finite field with
separable extension of function fields `K(Y) / K(X)`, and `τ : K(Y)^sep ≃ K(X)^sep` a ring
isomorphism restricting to the identity of `K(X)`. Write `G = Gal(K(X)^sep/K(X))`,
`H = Gal(K(Y)^sep/K(Y))`, embedded in `G` by `σ ↦ τ σ τ⁻¹` (`galoisTransportHom`), and `D` for
the decomposition group of the place of a completion choice `cx` at a closed point `x` of `X`.

The places of `K(Y)` above the place of `x` are the closed points `y` of `Y` above `x`, and they
correspond to the double cosets `D \ G / H`: the double coset `D s H` belongs to the point at
which the valuation of `K(Y)^sep` obtained from the valuation of `cx` through `s ∘ τ` is
centred (Serre, *Local Fields*, II §3, Theorem 1 and its Corollary 1, printed pp. 30–31, for
the places above a place and the factors of `L ⊗_K K̂`; I §7, Proposition 19, printed p. 20, for
the transitivity of the Galois group on the places above a place). Since the places of
`K(Y)^sep` above `y` are conjugate under `H`, the representative `s` of the double coset of `y`
can be chosen so that this valuation is equivalent to the valuation of any given completion
choice at `y`. `CoverPlaceDoubleCosetStatement` states this.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

set_option synthInstance.maxHeartbeats 400000 in
/-- **Double cosets and the points above `x`.** For a finite morphism `f : Y → X` of smooth
integral curves over a finite field `k` with separable extension of function fields, an
isomorphism `τ : K(Y)^sep ≃ K(X)^sep` restricting to the identity of `K(X)`, a closed point `x`
of `X` with a completion choice `cx`, and a completion choice `cy y` at every closed point `y` of
`Y`, there is `s : Y → Gal(K(X)^sep/K(X))` such that

* every `g ∈ Gal(K(X)^sep/K(X))` lies in the double coset `D (s y) H` of exactly one closed point
  `y` above `x`, where `D` is the decomposition group of the place of `cx` (included by
  `AlgEquiv.restrictScalarsHom`) and `H = Gal(K(Y)^sep/K(Y))` (included by
  `galoisTransportHom τ hτ`);
* for every closed point `y` above `x`, the valuation `a ↦ v_x(s y (τ a))` of `K(Y)^sep`, where
  `v_x` is the valuation of `K(X)^sep` given by `cx` (`PlaceCompletionDatum.sepValuation`), has
  the same valuation ring as the valuation of `K(Y)^sep` given by `cy y`. -/
def CoverPlaceDoubleCosetStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (X Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [QuasiCompact X.hom] [IsIntegral X.left]
    [SmoothOfRelativeDimension 1 Y.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] (hgen : f.left (genericPoint Y.left) = genericPoint X.left)
    (_ : letI := (f.left.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable X.left.functionField Y.left.functionField),
    letI := (f.left.functionFieldMap hgen).hom.toAlgebra
    ∀ (τ : SeparableClosure Y.left.functionField ≃+* SeparableClosure X.left.functionField)
      (hτ : ∀ a : X.left.functionField,
        τ (algebraMap Y.left.functionField (SeparableClosure Y.left.functionField)
            (algebraMap X.left.functionField Y.left.functionField a)) =
          algebraMap X.left.functionField (SeparableClosure X.left.functionField) a)
      (x : X.left.finitePoints) (cx : PointCompletionChoice X.left x.1)
      (cy : ∀ y : Y.left.finitePoints, PointCompletionChoice Y.left y.1),
      ∃ s : Y.left.finitePoints →
          Gal(SeparableClosure X.left.functionField/X.left.functionField),
        (∀ g : Gal(SeparableClosure X.left.functionField/X.left.functionField),
          ∃! y : Y.left.finitePoints, f.left y.1 = x.1 ∧
            ∃ (d : Gal(SeparableClosure X.left.functionField/
                  placeDecompositionField X.left cx.W cx.Q))
              (h : Gal(SeparableClosure Y.left.functionField/Y.left.functionField)),
              g = AlgEquiv.restrictScalarsHom X.left.functionField d * s y *
                galoisTransportHom τ hτ h) ∧
        ∀ y : Y.left.finitePoints, f.left y.1 = x.1 →
          ∀ a : SeparableClosure Y.left.functionField,
            cx.datum.sepValuation (s y (τ a)) ≤ 1 ↔ (cy y).datum.sepValuation a ≤ 1

end Langlands.Henniart.Laumon
