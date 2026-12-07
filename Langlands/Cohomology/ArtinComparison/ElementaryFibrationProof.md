# Elementary fibration neighbourhoods of complex points

`Langlands.Cohomology.ArtinComparison.artinElementaryFibrationNeighborhood` proves the Library
proposition `Langlands.Cohomology.ArtinComparison.ArtinElementaryFibrationNeighborhoodStatement`,
imported from `Langlands.Cohomology.ArtinComparison.ElementaryFibration`. Its type is exactly that
closed proposition; the statement module is unchanged. The file is a bridge to the extract of the
Stacks copy in `StacksCore/` and `StacksFrontier/` (see
[the roots and the import rule](../../../notes/library/roots-and-import-rule.md)).

```lean
theorem artinElementaryFibrationNeighborhood : ArtinElementaryFibrationNeighborhoodStatement
```

## Statement proved

For every \(n\), every affine scheme \(X\) over \(\mathbf C\) smooth of relative dimension
\(n+1\), and every complex point \(x\) of \(X\), there are a Zariski open \(U \subseteq X\)
containing the image of \(x\), an affine scheme \(S\) over \(\mathbf C\) smooth of relative
dimension \(n\), and a morphism \(f : U \to S\) over \(\mathbf C\) with curve compactification
data (`HasRelativeCurveCompactification f`): an open immersion \(j : U \to P\) and a closed
immersion \(i : D \to P\) over \(p : P \to S\) with \(p \circ j = f\), the image of \(j\) the
complement of the image of \(i\), \(p\) smooth of relative dimension \(1\), proper and
geometrically irreducible, and \(p \circ i\) finite, étale and surjective. This is the inductive
step of SGA 4, Exposé XI, Proposition 3.3, as explained on the page of the statement module.

```lean
def ArtinElementaryFibrationNeighborhoodStatement : Prop :=
  ∀ (n : ℕ) (X : Over (Spec (.of ℂ))) [SmoothOfRelativeDimension (n + 1) X.hom]
    [IsAffine X.left] (x : complexPoints X),
    ∃ (U : X.left.Opens) (S : Over (Spec (.of ℂ))) (f : openOver ℂ X U ⟶ S),
      x.left (IsLocalRing.closedPoint ℂ) ∈ U ∧ IsAffine S.left ∧
      SmoothOfRelativeDimension n S.hom ∧ HasRelativeCurveCompactification f.left
```

## The theorem of the copy

The copy proves Proposition 3.3 pointwise, over any algebraically closed field \(k\):

```lean
theorem Stacks.EtaleCohomology.existsElementaryFibrationNeighbourhood (k : Type u) [Field k]
    [IsAlgClosed k] : ExistsElementaryFibrationNeighbourhood k

def Stacks.EtaleCohomology.ExistsElementaryFibrationNeighbourhood : Prop :=
  ∀ (X : Scheme.{u}) (p : X ⟶ Spec (.of k)) (d : ℕ) [SmoothOfRelativeDimension d p]
    [IrreducibleSpace X], 1 ≤ d → ∀ x : X, IsClosed ({x} : Set X) →
    ∃ (U : X.Opens) (S : Scheme.{u}) (q : S ⟶ Spec (.of k)) (f : U.toScheme ⟶ S),
      x ∈ U ∧ IsElementaryFibration f ∧ SmoothOfRelativeDimension (d - 1) q ∧
        IsAffine S ∧ IrreducibleSpace S ∧ f ≫ q = U.ι ≫ p
```

Its `AlgebraicGeometry.IsElementaryFibration f` (SGA 4, Exposé XI, Définition 3.1) asks for an
open immersion \(j : U \to \bar X\), a morphism \(\bar f : \bar X \to S\) with
\(\bar f \circ j = f\), smooth of relative dimension \(1\), projective in the sense of a closed
immersion into a projective space over \(S\) (`IsProjectiveMorphism`) and geometrically
irreducible, and a reduced closed subscheme \(i : Z \to \bar X\) whose support is the complement
of the image of \(j\), with \(\bar f \circ i\) finite, étale and surjective.

## Proof

1. **From the copy's elementary fibrations to the Library's data**
   (`hasRelativeCurveCompactification_of_isElementaryFibration`). The data of
   `IsElementaryFibration f` give those of `HasRelativeCurveCompactification f` with
   \(P = \bar X\), \(D = Z\) and \(p = \bar f\): the copy's
   `isProper_of_isProjectiveMorphism` turns projectivity into properness, the equality of the
   image of \(i\) with the complement of the image of \(j\) gives the converse equality by taking
   complements, and reducedness of \(Z\) is not used.
2. **Precomposition with an isomorphism** (`HasRelativeCurveCompactification.precomp_iso`). If
   \(f : X \to S\) has the data and \(e : X' \to X\) is an isomorphism, then \(f \circ e\) has
   them with the open immersion \(j \circ e\), whose image is that of \(j\).
3. **The connected component of the point.** Let \(e : \operatorname{Spec}\mathbf C \to X\) be the
   point; it is a section of the structure morphism. As \(X\) is smooth over \(\mathbf C\) it is
   locally Noetherian, and the connected component \(W\) of the image of \(e\) is open
   (`Langlands.AlgebraicGeometry.connectedComponentOpen`); \(e\) factors through \(W\) by a section
   \(e'\) (`connectedComponentSection`, `connectedComponentSection_ι`). \(W\) is geometrically
   connected over \(\mathbf C\) (`geometricallyConnected_connectedComponentOpen`), hence integral,
   being smooth (`isIntegral_of_smooth_geometricallyConnected`), and it is smooth of relative
   dimension \(n+1\) as an open subscheme of \(X\).
4. **The point is closed in \(W\).** The section \(e'\) of \(W \to \operatorname{Spec}\mathbf C\)
   is a closed immersion (Mathlib's `isClosedImmersion_of_comp_eq_id`), so its image, the single
   point \(w_0\) over \(x\), is closed.
5. **The copy's theorem.** Applied with \(k = \mathbf C\), \(d = n+1\), the irreducible scheme
   \(W\) and the closed point \(w_0\), `existsElementaryFibrationNeighbourhood` gives an open
   \(U' \subseteq W\) containing \(w_0\), an affine \(S\) smooth of relative dimension \(n\) over
   \(\mathbf C\), and an elementary fibration \(f : U' \to S\) over \(\mathbf C\).
6. **Back in \(X\).** The open of the statement is the image \(U\) of \(U'\) in \(X\), the base is
   \(S\) over \(\mathbf C\), and the morphism is \(f\) precomposed with the isomorphism
   \(U \cong U'\) of the open immersion (`Scheme.Hom.isoImage`); it lies over \(\mathbf C\) because
   \(f\) does. The point lies in \(U\) since \(w_0\) lies in \(U'\), and the compactification data
   come from steps 1 and 2.

The theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Declarations used

From the extract of the Stacks copy (`StacksFrontier/`, module system files):

- `Stacks.EtaleCohomology.existsElementaryFibrationNeighbourhood`
  (`StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ElementaryFibrationNeighbourhoodExists`)
  and `Stacks.EtaleCohomology.ExistsElementaryFibrationNeighbourhood`
  (`StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ElementaryFibrationNeighbourhood`),
  SGA 4, Exposé XI, Proposition 3.3;
- `AlgebraicGeometry.IsElementaryFibration`
  (`StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.ElementaryFibration`), Définition 3.1;
- `AlgebraicGeometry.IsProjectiveMorphism` and `AlgebraicGeometry.isProper_of_isProjectiveMorphism`
  (`StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective`).

From the Library: `ArtinElementaryFibrationNeighborhoodStatement` and
`HasRelativeCurveCompactification` (`Langlands.Cohomology.ArtinComparison.ElementaryFibration`);
`connectedComponentOpen`, `connectedComponentSection`, `connectedComponentSection_ι` and
`geometricallyConnected_connectedComponentOpen`
(`Langlands.AlgebraicGeometry.PointedConnectedComponentGeometry`);
`isIntegral_of_smooth_geometricallyConnected` (`Langlands.AlgebraicGeometry.SmoothNormalDomainStalks`).

## Sources

- SGA 4, Tome 3, Exposé XI, Définition 3.1 and Proposition 3.3 (`sga4-1973-tome3-deligne-xvii-original-scan`,
  printed pp. 68–72, PDF pp. 71–75).
- The proof of Proposition 3.3 in Lean is that of the Stacks copy (AxiomMath/Stacks, commit
  `c496df0d9beea9deaeabcea8492605f9a0a2313b`, Apache-2.0), file
  `StacksFrontier/AlgebraicGeometry/EtaleCohomology/Duality/ElementaryFibrationNeighbourhoodExists.lean`
  with the construction under `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/`, through the
  extract of that library kept in `StacksCore/` and `StacksFrontier/`.
