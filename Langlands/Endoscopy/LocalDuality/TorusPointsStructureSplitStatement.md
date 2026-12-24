# The structure of maximal tori on `K`-points from the geometric statements

`Langlands.Endoscopy.LocalDuality.TorusPointsStructureSplitStatement : Prop`
is the implication

`MaximalTorusPointsConjugacyStatement → CartanPointsDecompositionStatement →
TorusWeylPointsFiniteStatement → TorusRationalPointsDivisibleStatement →
TorusPointsStructureStatement`

at a common universe `u`. The four hypotheses are stated in
`Langlands.GroupScheme.Absolute.MaximalTorusPointsStatement` (namespace
`Langlands.GroupScheme`) for a smooth affine group over an algebraically
closed field; the conclusion `TorusPointsStructureStatement` (module
`Langlands.Endoscopy.LocalDuality.TorusPointsStructureStatement`) is the
structure of maximal tori of `G_K` on `K`-points used in J.-P. Serre,
*Galois cohomology*, Springer 1997, III §4.3, proof of Theorem 4 (printed
p. 145).

## Mathematical origin

Let `F` be a field of characteristic `0`, `K` a separable closure of `F` and
`G` an affine group scheme locally of finite type over `F`. Since `F` is
perfect, `K` is an algebraic closure of `F`, and the base change `G_K` is
smooth (Cartier's theorem). The group `G(K)` of `K`-points of `G` is
identified with the group of rational points of `G_K` by
`GaloisPointComparison.baseChangeCoeffEquiv`.

* `G0` is the image of the `K`-points of the identity component. It is normal
  in `G(K)`. Since the identity component is defined over `F` and its
  formation commutes with base change (J. S. Milne, *Algebraic Groups*, 2017,
  Proposition 1.34, printed p. 16), `G0` is stable under `Gal(K/F)`. It has
  finite index in `G(K)`, since `G` has finitely many connected components
  and two rational points in one component differ by a point of the identity
  component.
* `T ≤ G0` and the conjugacy of maximal tori come from
  `MaximalTorusPointsConjugacyStatement` for `G_K`; `T` is commutative since
  `S` is.
* The subgroup `U` and its properties come from
  `CartanPointsDecompositionStatement` for `G_K`.
* The centralizer of `T` in `G0` has finite index in the normalizer of `T`:
  the centralizer of `T` in `G(K)` has finite index in the normalizer by
  `TorusWeylPointsFiniteStatement`, and `G0` has finite index in `G(K)`.
* `T` is the image of `S(K)` under the closed immersion `j`, which is
  injective on points, so divisibility and finiteness of `n`-torsion pass
  from `S(K)` (`TorusRationalPointsDivisibleStatement`) to `T`.

The module states the implication and does not prove it.
