# The untwisted identity on the standard GL induction

`IdentityStatement` collects the two nonarchimedean cases of
[AGIKMS, Theorem 3.5.1, p. 78](https://arxiv.org/abs/2410.13504v3)
used in §§6.2 and 6.5. The base field in the statement is the field
of the general linear group, denoted by $E$ in those applications.
The blocks are given by their representation data.

* `EqualExponentStatement` gives the identity with the L-normalized
  operator on tempered inducing blocks with equal shifts on every
  inversion. `CommonShiftIdentity` includes existence of the normalized
  identifications for an arbitrary common complex shift.
* `CoTemperedRowsStatement` gives the passage to unitary row quotients.
  `StringIdentity` applies this to the co-tempered representations in
  the image model of the centered discrete-series strings. It includes
  existence of the identifications preserving the Whittaker functional
  on the row standards and their descent. The normalizing factors on
  the quotients are the Arthur factors used in the row comparison.

The two block identities hold for arbitrary stabilizing permutations,
including nonadjacent repeated blocks. They give existence and uniqueness
of the normalized value $R$ for the specified character and self-dual
measure, and the equality $I(e)R=1$ for the indicated block maps $e$.
The statement has no chamber or Jacquet-family hypothesis.

## The self-map

`blockModel` uses the standard upper parabolic, the product Levi with
its block diagonal section and the square root of the modulus.
`BlockRealization` requires a lift with the Tits representative of
§1.7 and an operator on this model with the following two formulas.
Let $L$ reindex the tensor by the permutation and transport it to
the chosen realization of the permuted blocks.

1. The extension acts on a tensor $y$ by $(\bigotimes_i e_i)Ly$.
2. The normalized operator $N$ in the original tensor coordinates
   satisfies $L((Nf)(g))=(Rf)(g)$ for every section $f$ and every $g$.

These formulas make sense before composing the factors.
`BlockRealization` asserts existence of such an operator for each
`BlockIdentity` and gives both `Compares` and
`Classification.ParabolicModel.Operator.selfMap = 1` for every operator
with these formulas on the stated lift. The comparisons allow a change
of realization as in `ConsumerStatement`. The identity concerns the
GL induction and does not assert descent from a classical group.
