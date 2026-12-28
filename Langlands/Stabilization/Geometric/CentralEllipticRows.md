# Central translation of elliptic distributions

Arthur's central case of formal Jordan decomposition in *A stable trace
formula I*, §1, (1.3), p. 19, uses translated basis distributions. The proof
of Lemma 2.1 in *A stable trace formula III*, §2, pp. 16–18, uses the
central translates of the unipotent terms. This module gives sufficient
conditions for the translated labels from `CentralNormalization.jordan` to
belong to the extended elliptic sets of `CoefficientFamilies`. The conditions
and the argument below are derived from the two basis expansions and the
definitions of these sets.

## Hypotheses

Use the bounded rational centre modulo the given torus, with the chosen
representative of each class, and assume the test space is invariant under
translation. `CentralNormalization` gives the normalized basis vectors on
translated parts. `CoefficientFamilies.EllipticTransportInputs` adds two
compatibilities.

* For a unipotent orbital index, the functional at the translated orbit is
  proportional to the original functional on translated tests.
* For an elliptic pair on a proper group with unipotent image, there is a
  second elliptic pair. On matching tests for the second pair and matching
  translates for the first, the first stable functional is a fixed scalar
  times the second. If the second pair has an image, its part is the central
  translate of the original part.

These are hypotheses about orbital normalizations and transfer on the source
groups. The argument also uses `ProperTransfers.Matches` for existence of
matching functions and the identity of the transferred linear forms.

## Proof

Multiplication by a rational central point preserves the centralizer
functor. The induced isomorphism of identity components commutes with the
maps to the ambient group, so it transports the criterion for ellipticity
in terms of central cocharacters. Outside the level, commuting bounded
points have bounded product. This transports a global elliptic representative,
including its semisimple part. Uniqueness of the semisimple class places
the resulting orbital index in the translated part. Within that part,
proportional basis vectors have identical labels, by taking a coordinate
of the first vector. This proves `translate_ell`.

For `transfer_entry` and `inverse_entry`, extend the action on the source
basis linearly. Evaluation on tests identifies this map with translation on
all linear forms in its domain. Surjectivity of test translation gives
injectivity on labels. Checking coordinate functionals on basis vectors
then gives equality of the corresponding matrix entries, in either
direction, without a surjectivity assumption on the label map.

The inverse row transports every extended elliptic label that occurs in an
ordinary elliptic expansion. For the other branch, apply matching to both
proper pairs. If the second pair transferred to zero, the translated basis
vector would vanish on every test. Otherwise the two target vectors are
proportional in the same part and their labels agree. This proves
`translate_proper` and completes `translate_ΔEell`. Finally the forward
row gives `translate_ΓEell`. In both row arguments a nonzero entry puts the
two labels in the same part, so unipotence passes from one to the other.
