# Orbital measures for the fixed group of the signed twist

In `SignedOrbitModulusStatement`, $F$ is a nonarchimedean local field of
characteristic zero and $E/F$ a finite extension with an involutive
$F$-automorphism. Use the normed, topological and measure structures in the
Lean statement. Let $H$ embed topologically as the full fixed group of the
signed inverse transpose twist on $\mathrm{GL}_n(E)$. Let the finite-dimensional
ultrametric $F$-space $T$ have an action of $H$ and a linear topological
embedding $i$ into $M_n(E)$ with image the space of skew elements for the
signed adjoint. Assume $i$ intertwines the action with conjugation.

The action is continuous. For $x\in T$, define `signedOrbitDimension`
by
$$
m=\dim_F\operatorname{im}\big(v\mapsto [i(x),i(v)]\big).
$$
This is the rank of any endomorphism of $T$ representing that commutator
under $i$. Every Haar measure on the stabilizer of $x$ is right invariant
with the indicated locally compact Borel structures.

If $i(x)$ is nilpotent then `OrbitModulus` holds at $x$ in dimension $m$.
In particular every nonzero scalar $t\in F$ has a conjugator taking $x$ to
$t^2x$, with relative Haar modulus on the stabilizer equal to the $m$-th
power of the scalar Haar modulus of $t$. Given Haar measure on $H$, every
distribution $D$ satisfying `QuotientOrbital` for $x$ has support
$\overline{H\cdot x}$ and satisfies `Tempered.SquareHomogeneous` in
dimension $m$.

These assertions use `SignedTraceStatement` to apply
`TraceStabilizerUnimodularStatement`, `SkewConjugationStatement` and
`TraceModulusStatement` with form matrix one. The distributional conclusions
come from quotient integration and `OrbitScalingStatement`. Existence of
the quotient orbital distribution is a separate issue.
