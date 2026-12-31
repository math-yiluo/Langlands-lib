# A pair of Killing forms on corresponding factors

`Langlands.GroupScheme.KottwitzKillingDivisionStatement` isolates one
factor of the comparison in `KottwitzKillingDecompositionStatement`.
Work over a characteristic-zero field $K$ and a finite extension $E/K$.
Let $D/E$ be a central division algebra of degree $d>1$ and $V/E$ a vector
space of dimension $d$. Write $S$ and $T$ for the kernels of the trace
on $\operatorname{End}_E(V)$ and the reduced trace on $D$, respectively.

Let $A,C$ be finite-dimensional Lie algebras over $K$. Take a $K$-linear
embedding $i:S\to A$ preserving commutators and a $K$-linear map $j:T\to C$.
Suppose an extension $L/K$ gives an $L$-algebra isomorphism $e$ from the
scalar extension of $D$ to that of $\operatorname{End}_E(V)$ matching the
embedded scalars in $E$, and an $L$-Lie algebra isomorphism $F:C_L\to A_L$.
For each $x\in T$, assume $e(1\otimes x)$ lifts to some $z\in S_L$ with
$i_L(z)=F(1\otimes j(x))$.

Then the Killing self-pairings pulled back along $i$ and $j$, in this order,
admit a `KottwitzHilbert.TraceDecomposition` of index $d-1$.

This is an internal criterion. The split restriction is expected to be
nonzero by Cartan's criterion applied to the action of $i(S)$ on $A$,
since matrix units give a nonnilpotent action by a commutator. The
compatibility over $L$ is designed to apply `TraceZeroInnerComparisonStatement`
to the two pullbacks and hence to use the division and transfer constructors
of the decomposition. The statement assumes the maps and their compatibility.
