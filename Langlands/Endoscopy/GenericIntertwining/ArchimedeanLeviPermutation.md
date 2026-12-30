# Width-preserving permutations and the parameter of each GL factor

For the product coordinates of AGIKMS §§1.7 and 2.5, let the source
widths be \(m_i\) and the target widths \(n_j\). Fix a bijection
\(p\) from source labels to target labels with \(m_i=n_{p(i)}\).
`permuteBlocks` transports any family depending on those widths. For
example it takes the representation and its Weil parameter at \(i\) to
label \(p(i)\). The computation at that label is just transport along
the equality of dimensions, so `permuteBlocks_rel` preserves any
pointwise relation between the two families.

## The action on the inducing space

Let \(e,f\) be topological group charts for the two Levis. For a target
block change \(D_j=(\alpha_j,\chi_j)\), a continuous residual pullback
\(\beta\) and a continuous complex scalar character \(\eta\),
`permuteLevi` gives the representation on the original Hilbert space
with action at \(f(b,r)\)
\[
  \eta(r)\prod_i\chi_{p(i)}(b_{p(i)})\;
  \pi\bigl(e((\alpha_{p(i)}(b_{p(i)}))_i,\beta(r))\bigr).
\]
`sourceChart` implements the width identifications in this formula.
The direction of the substitution is the pullback direction of §1.7.

`IsHilbertBlockModel.permute` assumes an isometric identification of
the target residual representation with the indicated scalar times
the residual pullback. It rewrites the original factor family in the
new labels and applies `IsHilbertBlockModel.change` using the identity
isometry on each GL space. The residual hypothesis includes unchanged
residual data by taking both maps to be identities and the character
trivial.

## Parameters

`permuteReal` and `permuteComplex` start from a Hilbert block model
and the irreducible unitary tempered GL factors with their individual
parameters. They transport these relations along \(p\) and apply the
comparisons in `ArchimedeanGLSigned` independently at each target label.
For real GL blocks one obtains matrix parameters equal to the old
matrices or their inverse transposes, times the indicated imaginary
Weil powers. For complex GL blocks the new lists are `signedCharacters`,
allowing field conjugation, duality and a normalized imaginary shift.
These statements supply the changed block model and its GL parameters.
They do not require a parameter assignment for the residual group, or
assert that an arbitrary choice of substitutions comes from an ambient
Weyl representative.
