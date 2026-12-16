# Flags from triangular bracket coordinates

Let $E$ be a subalgebra of a complex Lie algebra $L$. For distinct indices
in a list $s$, choose vectors $y_i\in E$ and linear forms $d_i$ dual to
these vectors, so $d_k(y_i)=\delta_{ki}$. Let $\alpha_i$ be linear forms on
$L$ vanishing on $[E,E]$, with $\alpha_i(y_i)=0$. Order the indices by
weakly decreasing real height. `TriangularCoordinates` requires

$$
d_i([x,z])=\alpha_i(x)d_i(z)-\alpha_i(z)d_i(x)
$$

for $x,z\in E$ whenever both have zero coordinates at all indices of
strictly greater height. This allows ties in the heights as well as
repetitions among the characters.

`TriangularCoordinates.flag` constructs a `Flag` from the joint kernel in
$E$ to $E$, with the quotient characters in reverse list order. The proof
removes the first coordinate. Its bracket identity holds on all of $E$ by
maximality of its height, so its kernel in $E$ is a Lie subalgebra. The
vector and character supply a `VoganLieStep` back to $E$. Every remaining
vector lies in the kernel by duality, and the removed coordinate now
vanishes automatically in the hypotheses of all remaining identities.
Induction constructs the shorter flag, and `Flag.trans` appends the last
step. For the empty list the joint kernel is all of $E$.

This is an internal construction for using the acyclicity argument of
`VoganLieAcyclic` when the added Lie directions are weight vectors and
bracketing with opposite root vectors strictly lowers height.
