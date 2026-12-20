# Absolute transfer on a direct product and the Levi orbital sums: proof

`Langlands.Endoscopy.Tempered.DirectProduct.geometricProductTransfer` proves
[`GeometricProductTransferStatement`](GeometricProductTransferStatement.md) in its three
universe parameters `u`, `w` and `z`, for the type exactly as stated there. It is the
auxiliary theorem `geometricProductTransfer_of` applied to
`Langlands.Endoscopy.Tempered.DirectProduct.normProduct`, a proof of
[`NormProductStatement`](NormProductStatement.md) (see [its proof page](NormProductProof.md)),
and `Langlands.Endoscopy.Tempered.DirectProduct.whittakerProduct`, a proof of
[`WhittakerProductStatement`](WhittakerProductStatement.md) (see
[its proof page](WhittakerProductProof.md)). The sources and the meaning of
the hypotheses are on the statement page. The proof uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

`geometricProductTransfer_of` assumes `NormProductStatement` in the universes `u, u, w, z`
(the index type and the representative types of the source and target families) and
`WhittakerProductStatement` in universe `u`, and concludes
`GeometricProductTransferStatement` in `u, w, z`. Of the norm statement it uses the
coordinatewise descriptions of strong regularity and of matching and its last clause, which
turns `ClassLists` into `ProductLists`. Of the factor statement it uses the product formula
for `Pieces.absolute`. The geometric class property `Geometry.UniqueClass` enters only as the
hypothesis of the norm statement. `CharacterProductStatement` is not used: its two
consequences needed here are checked directly.

The module makes the statement module's declarations `quotientMeasurable` and
`quotientBorel` (the Borel σ-algebra on a left coset space) local instances again, so that
the quotient measures carry the same measurable structure as in the statement.

## Notation

Write $\Delta_i(y_i,\delta_i)$ for `(A i).delta ε (y i) (δ i)` and $\Delta(y,\delta)$ for
`B.delta ε y δ`. By definition $\Delta_i(y_i,\delta_i)$ is the absolute factor of the pieces
`(A i).terms` when $y_i$ is strongly regular (`Geometry.Strong`) and matches $\delta_i$
(`Geometry.Matches`), and $0$ otherwise; $\Delta(y,\delta)$ is defined in the same way from
`B.terms`, `productStrong` and `productMatches`.

## The product identity

The first conclusion is $\Delta(y,\delta)=\prod_i\Delta_i(y_i,\delta_i)$ for all $y$ and
$\delta$, including the pairs where either side vanishes. By the norm statement,
`productStrong D y` holds exactly when every $y_i$ is strongly regular, and
`productMatches D y δ` holds exactly when $y_i$ matches $\delta_i$ for every $i$.

- If $y$ is strongly regular and matches $\delta$, then so does every coordinate, and both
  sides are absolute factors of pieces. The field `pieces` of `FormulaBlocks` gives
  `PieceBlocks` between the product pieces and the individual ones, and the fields
  `domain`, `source` and `target` are the remaining hypotheses of the factor statement for
  the Whittaker data `B.action` and `(A i).action`. Its conclusion
  `p.absolute ε d = ∏ i, (q i).absolute ε (e i)` is the identity.
- Otherwise $\Delta(y,\delta)=0$. Some coordinate $i$ fails to be strongly regular or fails
  to match: if every coordinate satisfied both conditions, the norm statement would give
  them for the product. Then $\Delta_i(y_i,\delta_i)=0$ and the product vanishes
  (`Finset.prod_eq_zero`).

## The lift law

Let $\kappa_i$ be characters of the kernels of the projections $p_i$ (`projections D i`)
such that each $\Delta_i$ satisfies `TransferLaw` with the twist $\theta_i$
(`twists D i`) and the trivial source character, and let $y,y'$ be lifts with the same
projection. Put $z=y'y^{-1}$ (`liftDifference`), an element of the kernel of the product
projection, with coordinates $z_i=y'_iy_i^{-1}$ (`kernelCoordinates`). By the product
identity both sides of the lift law are products over $i$. In coordinate $i$, twisted
conjugation by the twist `piTwist (twists D)` is twisted conjugation by $\theta_i$, and
$y'_i=z_iy_i$. The law for $\Delta_i$, applied to $z_i$, $y_i$, $x_i$ and $\delta_i$, gives

$$
\Delta_i\big(y'_i,\,x_i^{-1}\delta_i\theta_i(x_i)\big)=\kappa_i(z_i)^{-1}\,\Delta_i(y_i,\delta_i).
$$

Multiplying over $i$ (`Finset.prod_mul_distrib`, `Finset.prod_inv_distrib`), the factor in
front is $\big(\prod_i\kappa_i(z_i)\big)^{-1}$, which is the value of
`auxiliaryProduct (projections D) κ` at $z$ by the definitions of `auxiliaryProduct` and
`externalCharacter` (`MonoidHom.finsetProd_apply`, `Units.coe_prod`).

## Whittaker characters

Let each $\chi_i$ on $U_i$ be preserved by $\theta_i$ (`PreservesCharacter`). The product
subgroup $\prod_i U_i$ (`Subgroup.pi Set.univ U`) is its own preimage under the product twist,
because membership is tested coordinatewise and each $U_i$ is its own preimage under
$\theta_i$. For $u$ in the product subgroup with twisted image in it, the value of
`whittakerCharacter U χ` is $\prod_i\chi_i(u_i)$ (`MonoidHom.finsetProd_apply`), and each
factor is unchanged when $u_i$ is replaced by $\theta_i(u_i)$, by the preservation property
of $\chi_i$ at the coordinate `subgroupCoordinate U i u`.

## The Levi comparison

Fix the measures, the two Levi families `S` and `T` and the hypotheses of the last
conclusion. Write $\delta_{i,r}$ for `S.point i (y₀ i) r`.

1. `ProductLists D S.point T.point` is the last clause of the norm statement applied to the
   hypothesis `ClassLists D S.point T.point`; the finiteness instances are the fields `fin`
   of the families.
2. `sourceSum D S B ε y₀ f = S.productSum y₀ f`. The two sums run over the same tuples $r$
   and have the same orbital integrals. The weight of `sourceSum` is
   $\Delta\big(y_0,(\delta_{i,r_i})_i\big)$, which equals $\prod_i\Delta_i(y_{0,i},\delta_{i,r_i})$ by
   the product identity, and this is $\prod_i$ `S.weight i (y₀ i) (r i)` by the hypothesis on
   the source weights.
3. `stableSum D T y₀ h = T.productSum y₀ h`, because every target weight is $1$, so the weight
   $\prod_i 1=1$ of `productSum` disappears (`Finset.prod_const_one`, `one_mul`).
4. By 2 and 3, `OrbitalMatch D S T B ε f h` is the equality of the two product sums for every
   tuple $y_0$.
5. If no $\delta$ matches $y_0$ (`productMatches`), every weight
   $\Delta\big(y_0,(\delta_{i,r_i})_i\big)$ of `sourceSum` is $0$ by the definition of
   `ProductFormula.delta`, so the source sum vanishes for every test (`Finset.sum_eq_zero`).
   For matching tests `OrbitalMatch` identifies the stable sum at $y_0$ with this source sum,
   so it vanishes too.
6. On a pure tensor $\otimes_i f_i$ (`SchwartzBruhat.piTensor f`), the source sum is
   `S.productSum` by 2, and `LeviOrbitFamily.productSum_piTensor` writes it as
   $\prod_i$ `S.factorSum i (y₀ i) (f i)`; it applies because the twists are continuous by
   hypothesis.
7. The same holds on the target by 3 and `productSum_piTensor`, the identity twists being
   continuous.
8. If `S.factorSum i a (f i) = T.factorSum i a (h i)` for all $i$ and $a$, then by 6 and 7
   both sums at every $y_0$ are products of equal factors, so the pure tensors satisfy
   `OrbitalMatch`.

The hypothesis `ProductIntegrability` is not used: on pure tensors the families' own
integrability fields are the inputs of `productSum_piTensor`, and the other conclusions are
identities of finite sums with the same terms.
