# Weyl integrals between two rational flags

This is an internal construction for the intertwining families in Steps 1 and 2 of the proof of AGIKMS, Theorem 6.5.1. It works in a connected reductive group over a nonarchimedean local field. The source and target are the normalized point series `FlagCompact.series` in the same compact model. The Levi schemes and the two split component schemes may differ.

## The lift and the target

Write $p:P\to G$ and $l:M\to P$ for the source inclusions and use primes for the target. Suppose $g\in G(F)$ and $i:M\simeq M'$ satisfy
$$p'l'i=\operatorname{Int}(g)pl.$$
Assume that every target character pulls back to the corresponding source character, and give an equivalence $E$ from the transported inducing representation to the target representation. `FlagCompact.change` applies `Valuations.pointChange` with the canonical decompositions and Iwasawa factorizations of both flags. The representative is $g$ and the identification of coefficient spaces at each parameter is $E$. The pullback of the target has parabolic and radical given by the rational point images of $\operatorname{Int}(g)^{-1}p'$ and $\operatorname{Int}(g)^{-1}p'n'$, where $n'$ is the radical inclusion of the target presentation.

## The integral

Supply a root presentation of that pullback with Levi inclusion $l'i$ and the source split component. The equality of ambient Levi embeddings follows by composing the displayed equality with inverse conjugation. The pullback presentation provides its own represented opposite and geometric opposite radical by `oppositeDecompositionModel`. For the positive radical in the pullback we can use $n'$ itself, since the radical is intrinsic to $P'$.

`FlagCompact.integral` thus applies `DiagonalBlocks.integral` to a diagonal block description and a diagram step. The source representation is assumed admissible and of finite length. Haar measures on the pulled-back radical and its intersection with the source radical, together with a compatible locally finite, open-positive quotient measure, remain explicit. On the resulting open domain the Weyl change and quotient measure are the specified ones and the scalar is the ratio of the supplied regular functions. The denominator must be nonzero at some parameter. Its nonvanishing on this domain follows from the definition of the domain.

The construction leaves the choice of lift, inducing equivalence, block data, measure normalization and regular functions to each particular arrow. It makes no assertion of regularity at the marked parameter.
