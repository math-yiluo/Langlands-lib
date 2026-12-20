# Normalizing a tensor of block identifications

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, §1.9, p. 28, normalizes the identification of inducing data by a
Whittaker functional on the standard module of the Levi. The same principle
is used on the tempered inducing factors in Lemma 3.4.1(2), p. 70, and in
the right rectangle on p. 72. `LeviTensorNormalizationStatement` formulates
the common linear algebra of these normalizations for the block product
of general linear groups.

Assume positive total rank, invariance of the additive character under
the continuous field involution, and a block permutation $w$ taking the
pinned reversal of $D$ to $D$. The chosen family $\pi'$ is the resulting
permuted twist of $\pi$, identified by equality. There must be block
equivalences from $\pi'$ to $\pi$. `HasWhittakerBlocks` requires scalar
endomorphisms and a one-dimensional space of Whittaker functionals on
each $\pi_i$. This allows a reducible standard module when it has these
two properties.

For block equivalences $e$, `leviIdentification` is the linear operator
on the original tensor obtained by pinned reversal, permutation, transport
by the stated equalities and application of $\bigotimes_i e_i$. The
statement gives a Whittaker line on the Levi tensor at parameter zero and
existence of a choice satisfying `IsLeviNormalized`. Every such operator
preserves every functional on that line. All normalized choices give the
same tensor product $\bigotimes_i e_i$. The individual $e_i$ may still be
rescaled by scalars whose product is one.

The reason to expect uniqueness is that the ratio of two choices is
scalar on each block, and preservation of a nonzero functional fixes the
product of those scalars. For existence one can normalize the product by
rescaling one factor. The permutation need not give an involution, so no
involutivity of the Levi operator is asserted. This file states the
normalization result and does not prove it.
