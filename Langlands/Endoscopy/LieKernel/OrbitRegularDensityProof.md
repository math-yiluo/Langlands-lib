# The regular part of a transformed orbital integral

`OrbitRegularDensityProof.orbitRegularDensity` proves
`OrbitRegularDensityStatement` from `OrbitDensityReduction`. Let $F$ be a
characteristic-zero nonarchimedean local field and $G$ a connected reductive
affine group scheme locally of finite type over $F$. Use the character $\psi$
and kernel data $P$ of the statement, including the given coherent orbital
measures. Fix a regular semisimple $x$ and write $R$ for the regular
semisimple locus in $V=\mathfrak g(F)$.

There is a function $\theta$ on $V$, zero off $R$, locally constant at each
point of $R$ and invariant under $G(F)$, such that
$$
 P.J(x,P.\mathrm{hat}(f))=\int_V f(z)\theta(z)\,dP.dx(z)
$$
for every Schwartz–Bruhat function $f$ supported in $R$. Here `P.hat` uses
the positive sign, with integrand $\psi(B(z,y))f(z)$ at the argument $y$,
where $B$ is the given pairing and `P.dx` is self-dual. Only the orbital
measure at $x$ is used, so the proof requires no comparison between measures
at different orbits. The construction is independent of the field `P.iHat`.
It gives the identity on regular tests without asserting an estimate near
the singular locus.

## Uniqueness and gluing

This is a local argument applied to the representatives from
`OrbitAveraging.compact_density`. The measure `P.dx` is additive Haar by
`FourierProof.testFourier`. The compact open subgroup basis of the finite
dimensional space $V$ makes it totally disconnected, and the regular locus
is open by `RegularLocal.isOpen_regular`.

If two functions constant near $z$ give the same integrals against all tests
in a neighborhood of $z$, choose a compact open neighborhood $S$ of $z$
inside that neighborhood and both constancy sets. Its indicator is a test.
The two integrals are the two values at $z$ multiplied by the same positive
finite measure of $S$. Cancelling it proves `unique_at`.

For each $z\in R$, choose a compact open neighborhood inside $R$ and take
$\theta(z)$ from the representative on that neighborhood. Set $\theta=0$
elsewhere. The lemma `glue` compares this choice pointwise with any locally
constant representative on an open subset of $R$ by applying `unique_at`
on the intersection of the two neighborhoods. Thus $\theta$ is locally
constant on $R$. For an arbitrary test with support in $R$, the support
itself is compact and open. Its representative agrees with $\theta$ there,
which proves the integral identity.

## Invariance of the representative

For $g\in G(F)$, `transport` uses `FourierProof.testFourier` to take the
test $b(z)=f(g^{-1}\cdot z)$ with Fourier transform
$\widehat b(y)=\widehat f(g^{-1}\cdot y)$. This test still has regular
support. The quotient translation identity `OrbitAveraging.orbit_invariant`
and the fixed discriminant factor give $P.J(x,\widehat b)=P.J(x,\widehat f)$.
Apply the representation to $b$ and change variables by $g$, which preserves
`P.dx`. This proves the same formula for $f$ with $\theta(g\cdot z)$ in
place of $\theta(z)$. Both functions are locally constant at every regular
point, so `unique_at` proves pointwise invariance there. The complement of
$R$ is stable and both functions vanish on it.

The [proof by local vanishing](OrbitRegularDensityByVanishing.md) obtains the same density formula by first testing functions of integral zero.
