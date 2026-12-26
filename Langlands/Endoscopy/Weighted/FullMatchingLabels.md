# Finiteness of the full set of matching pairs

In *À propos du lemme fondamental pondéré tordu*, §5.4, pp. 152–153,
Waldspurger first parametrizes the rational classes by pairs \((y,X)\),
then discards the twists that miss the hyperspecial coset. Here we
prove finiteness of the set of pairs already at the first step.
The argument also allows a twist with no rational Lie representatives.

For a `CommonTwists.Full` family `V`, `label` assigns each member of
`V.All` the representative of its rational conjugacy class in the
original sum. The coverage of the matching locus makes `label`
surjective. Two labels agree exactly when the products are conjugate
under the rational Levi, by separation of the representatives and
injectivity of the Levi inclusion. Equivalently the products in
geometric coordinates are conjugate by an element of the image of the
rational points. This uses the equivariance and injectivity of the
coordinate map and the rational group isomorphism of the Levi model.

For a pair \(p\) with twist \(y\), let \(I,N\) be the rational points
of the conjugates by \(y\) of the isotropy subgroup and its neutral
subgroup, viewed inside the geometric group. Write \(R\) for the image
of all rational Levi points and \(Z\) for the geometric centralizer of
the product. The descent family count gives

\[
  |\operatorname{label}^{-1}(\operatorname{label}(p))|
  [Z\cap R:Z\cap N] = [I:N].
\]

`label_count` proves this identity and nonvanishing of the right side
as a natural number. Indeed the geometric relative index is finite by
`HyperspecialMatching.relIndex_ne_zero`. Conjugation preserves it,
pullback to the rational subgroup preserves finiteness, and the
injection into geometric points preserves the resulting index.
This calculation works before the identification of the numerator
with the number of surviving twists on the restricted family.

Thus every label fibre has nonzero natural cardinality and is finite.
`finite_all` decomposes the set of pairs over the finite label set,
and `finite_vectors` embeds the representatives at each twist in that
set of pairs. This gives finiteness even for twists discarded in the
support calculation, without needing to count twists with empty fibres.
