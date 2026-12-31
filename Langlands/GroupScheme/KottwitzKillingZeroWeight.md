# Extending a Killing form comparison from the zero weights

`kottwitzKillingZeroWeight` proves `KottwitzKillingZeroWeightStatement`.
Given split tori mapping to two connected reductive groups, it extends
an index-$r$ trace decomposition on the zero weights to one of the full
Killing self-pairings, assuming the ambient Lie algebras have the same
dimension. The ground field has characteristic zero.

For a homomorphism $i:S\to G$, `split_killing` uses
`IsSplitTorus.exists_cocharacter_centralizer` to choose a cocharacter of
$S$ whose composite $\chi$ with $i$ has the same centralizer as $i$.
Evaluating the two descriptions of the centralizer on dual numbers
identifies the zero weights of $i$ and $\chi$. The power-character
spaces of $\chi$ span the Lie algebra, and
`Lie.mem_weightSpace_powerHom_iff` identifies them with the integer
eigenspaces of the bracket with its tangent vector.
`Lie.hasCentralRadical_of_isConnectedReductive` supplies centrality of
the solvable radical. Consequently `KottwitzHilbert.killing_hyperbolic`
splits off a hyperbolic summand from the ambient Killing self-pairing.
The remaining function is exactly its restriction to the original zero
weight.

In `extend_comparison`, the evenness of the restricted self-pairings
allows the use of `TraceDecomposition.fill` with the identity transfer.
Only its equality of dimensions is needed. Subtracting equal zero-weight
dimensions from the equal ambient dimensions gives
$2\dim P=2\dim Q$ for the positive spaces in the two splittings.
Choose a linear equivalence $u:P\to Q$. Then
$(q,\ell)\mapsto(u^{-1}q,\ell\circ u)$ identifies the hyperbolic
functions on $Q\times Q^\vee$ and $P\times P^\vee$. This gives an
index-zero comparison by `same` and `change`. Adding it to the given
comparison by `sum` preserves $r$. A final `change` along the inverse
splittings recovers the original ambient spaces.
