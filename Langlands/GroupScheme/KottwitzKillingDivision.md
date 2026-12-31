# Comparing one pair of restrictions of ambient Killing forms

`Langlands.GroupScheme.kottwitzKillingDivision` proves
`KottwitzKillingDivisionStatement`. It compares the pullbacks along the
specified maps $i:S\to A$ and $j:T\to C$, with $S$ the trace-zero
endomorphisms of an $E$-space of dimension $d>1$ and $T$ the reduced-trace-zero
subspace of a central division algebra $D/E$ of degree $d$.

The pullback $B$ along $i$ is nonzero by `specialLinear_killing_ne_zero`.
Symmetry and invariance follow from the corresponding identities for the
trace form of the adjoint representation, using compatibility of $i$ with
commutators.

The proof checks that pulling back the Killing form along $i$ commutes
with scalar extension by induction on tensors in both arguments. For
$x\in T$, take the lift $z$ provided by the hypotheses. Since
$i_L(z)=F(1\otimes j(x))$, invariance of the Killing form under a Lie
algebra isomorphism gives

$$B_L(z,z)=\kappa_{C_L}(1\otimes j(x),1\otimes j(x))
=\kappa_C(j(x),j(x))\quad\text{in } L.$$

Now `traceZeroInnerComparison` applies to $B$ and the self-pairing pulled
back along $j$. The resulting common surjective functional transfers the
pair from `TraceDecomposition.division` to these two self-pairings.
`TraceDecomposition.transfer` preserves the index $d-1$.
