# Branching for the four changes of Jordan data

This module derives the four nonterminal inputs of `Derivatives` from
supported induction and first derivative identities for the tempered
packets of the same Aubert family. These are the reductions of AGIKMS
§§5.2–5.3 (pp. 98–102) for the sign formula in Proposition 5.1.2.
The packet at each key is `swap.old`, so the source and target pairings
are already in the component coordinates used for the sign formula.

For induction, `Entry.Change.Induction` specifies equality of the
retained blocks, an induction matrix, a character identity on supported
tests, the extra twist comparison for even orthogonal targets, and the
rank change on positive coefficients. Keeping all good blocks, or
deleting two identical good blocks, gives a map of component quotients
from the smaller parameter to the larger one. The proof of `induces`
uses `BlockInclusion.of_full` or `BlockInclusion.of_pair` respectively.
Equality of blocks gives equality of their dimensions, so extension by
zero preserves the determinant. With independence of the ambient
characters, `SupportedIdentity.branching` gives the required weighted
identity. This is the inclusion used for Levi induction, without any
choice of new packet labels.

For shortening a block by two or removing a block of length two, the
map goes from the larger parameter to the smaller one. `Derivative`
requires a `JordanShortening` with the same occurrence embedding as the
change of parameter. The weighted identity is supplied by a
`TopPacketDerivative` of order one, for instance from
`TopPacketDerivative.of_splits`. The projection on components preserves
each retained generator. By `coeff_one`, the real part of a coefficient
is the natural multiplicity, since the normalizing factorial is one.
Thus the coefficients have nonnegative real parts. Nonvanishing on the
chosen label and support on the smaller group give a positive
coefficient there. The rank drop on positive natural multiplicities
therefore applies to the coefficients used by `Differentiates`.

`Branches.derivatives` combines these deductions at the indicated ranks
for the paired, repeated, shortened and removed blocks. It takes the
sign normalization, parity and identification of blocks, positivity
for the paired part and the rank-zero conclusion for reduced entries
as separate inputs. The supported identities, derivative nonvanishing
and geometric rank changes are hypotheses of the construction.
