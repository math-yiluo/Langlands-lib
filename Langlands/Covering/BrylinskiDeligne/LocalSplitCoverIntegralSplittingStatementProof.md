# Proof of `IntegralSplittingStatement`

The theorem `Langlands.Covering.BrylinskiDeligne.LocalSplitCover.integralSplittingStatement`
proves `Langlands.Covering.BrylinskiDeligne.LocalSplitCover.IntegralSplittingStatement`
in the two universes of the statement. In the tame case the character map from
splittings of the \(n\)-fold cover over \(K=\langle x_\alpha(\mathcal O),
T(\mathcal O)\rangle\) to compatible characters of \(T(\mathcal O)\) is a
bijection.

The proof applies `integralSplittingStatement_of_integralRootSplitting`
to `integralRootSplitting`. The former uses
`IntegralSplitting.compatibleCharacter_injective` for injectivity. For
surjectivity it joins the image of the integral Steinberg subgroup under
the Steinberg lift with the torus splitting attached to a compatible
character \(\chi\). The torus image normalizes the Steinberg image, so
every element of the join is a product from the two images. For a product
in the projection kernel, the Steinberg factor projects to a point of the
simply connected torus with unit simple-coroot coordinates. Its lift agrees
with the lift of the corresponding product of integral torus words by
`integralRootSplitting`. Compatibility of \(\chi\) then identifies the two
lifted factors as inverses. The join projects isomorphically to \(K\), and
the inverse projection gives a splitting whose character is \(\chi\).

## References

- W. T. Gan and F. Gao, *The Langlands–Weissman program for
  Brylinski–Deligne extensions*, Astérisque 398 (2018), §4, printed p. 207
  for \(K\), Proposition 4.1 and step (e) of its proof, printed pp. 209–210,
  for the torus-word lift underlying compatibility, and Theorem 4.2 and
  the following remark, printed p. 211, for the tame splitting setting.
- H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes
  semi-simples déployés*, Ann. Sci. École Norm. Sup. (4) 2 (1969), §12,
  Theorem 12.1 and the following paragraph, printed pp. 57–58, for the
  integral Steinberg kernel underlying `integralRootSplitting`.
