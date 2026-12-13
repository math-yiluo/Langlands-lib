# Segment heads from the endpoint criterion and ordered embeddings

`Langlands.AllFieldBZ.segmentHeadSquareIntegrableReduction` proves `SegmentHeadSquareIntegrableReductionStatement`. The proof uses the endpoint criterion and ordered special embeddings as hypotheses. It specializes both to the package of a field with its given instances. All representations below have complex coefficients.

## Scalar characters

Let $A$ be a representative of the base of a segment of length $m$ and rank $r$, with scalar character $\omega$. In the notation of `headCharacter`, the head has scalar character

$$
  a\longmapsto \omega(a)^m |a|^{mr(m-1)/2}.
$$

Here $|\cdot|$ is the residue-normalized absolute value. The proof adapts the scalar computation of `Langlands.Representation.Classification.SegmentConstituentCentralCharacterProof` to `LocalFieldPackage`. An ambient scalar commutes with the argument of an induced function, belongs to the parabolic and has modulus one there. Covariance therefore reduces its action to that on the tensor of the inducing blocks. The determinant powers on the blocks contribute $r$ times the sum of $0,\ldots,m-1$ to the exponent. The isomorphism `segmentInducedIsoOfRepresented` lets us use the chosen representative $A$ in the head relation. The scalar action descends along the surjective intertwiner. A root of unity has normalized absolute value one, giving the required restriction.

## The endpoint inequality for heads

Suppose a segment head embeds in normalized induction from blocks of sizes $s_t$ with scalar characters $\omega_t$. Evaluation gives a nonzero map from the normalized Jacquet module to the external tensor of the blocks. In particular that Jacquet module is nonzero. Since the head is a quotient of the uniform cuspidal induction, `uniformJacquetVanishing` forces $r\mid s_t$ for every $t$.

Set $c_t=s_t/r$ and $k_t=m-\sum_{u<t}c_u-c_t$. By `divisibleBlockSegmentJacquet`, the Jacquet module is equivalent to a tensor of heads of length $c_t$ beginning at the twist by $k_t$. For any $a$ act by the Levi element which is scalar $a$ in block $t$ and identity elsewhere. On the source of the nonzero map it acts by the corresponding subsegment character, and on the target it acts by $\omega_t(a)$. Applying the intertwining identity at a vector with nonzero image gives equality of these scalars. This avoids any choice of isomorphisms of the separate blocks.

Choose a base scalar character by admissible Schur's lemma. The calculation above applied to the twisted base gives, at a uniformizer $\varpi$,

$$
 \frac{\log\|\omega_t(\varpi)\|}{s_t}
 =\frac{\log\|\omega(\varpi)\|}{r}
   +\left(k_t+\frac{c_t-1}{2}\right)\log|\varpi|.
$$

For distinct first and last indices $i,j$, the counts sum to $m$, so $k_j=0$ and $k_i=m-c_i\ge c_j>0$. Hence the parenthesized expression is strictly larger for $i$ than for $j$. Since $\log|\varpi|<0$, the normalized logarithm is strictly smaller for $i$. The endpoint criterion now gives essential square-integrability.

## Recovering a single segment

An irreducible essentially square-integrable representation is smooth by admissibility. Take the ordered embedding of the corresponding smooth object. The positive total degree excludes an empty product. If there are two or more blocks, the endpoint criterion forces a strict increase of the normalized logarithm from first to last, contradicting the antitone order of the embedding. With one block, `singleBlockNormalizedProductEquiv` identifies the product with the head after reindexing. The resulting injection into an irreducible is surjective, yielding the desired equivalence with the stated rank transport.

## Uniqueness and existence

After changing the base representative by `segmentInducedIsoOfRepresented`, both heads are equivalent to the same canonical head quotient by `nonempty_headEquiv`. Existence is `Classification.segmentHeadExistence`. These arguments and the scalar character calculation use neither embedding hypothesis.
