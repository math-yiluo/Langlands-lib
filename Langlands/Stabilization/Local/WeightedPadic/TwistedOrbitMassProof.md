# Local finiteness on arbitrary twisted orbits

`twistedOrbitMass` proves `TwistedOrbitMassStatement` from
`SingularOrbitalReduction`. Write \(G\) for the rational points of the source
group over the nonarchimedean local field of characteristic zero and \(\theta\)
for the given twist. For every \(x\), the subgroup used in the proof is the full
twisted centralizer
\[
H=\{g\in G:g^{-1}x\theta(g)=x\}.
\]
The proof constructs a quotient measure compatible with the given Haar measure
on \(G\) and a choice of Haar measure on \(H\). The measure of the inverse image
of each compact set under \(Hg\mapsto g^{-1}x\theta(g)\) is finite.

## Jordan decomposition and the neutral component

`existsUnique_semisimplePart` gives \(x=zs=s\theta(z)\), where \(s\) is
twisted semisimple and \(z\) is unipotent. Thus the automorphism
\(\operatorname{Int}(s)\theta\) fixes \(z\). Take a smooth affine model \(Z\)
of its fixed group using `exists_smooth_fixedModel`.

`TwistedMass.neutral` shows that \(z\) comes from the rational points of
\(Z^\circ\). Let \(n\) be the order of the finite quotient of \(Z(F)\) by
its rational identity subgroup. The unique unipotent \(n\)-th root \(v\)
of \(z\) is fixed too, since its image under the automorphism is another
such root. Lift \(v\) to \(w\in Z(F)\). The image of \(w^n\) in the quotient
is trivial by the order formula for finite groups. Hence \(w^n\) lifts to
\(Z^\circ(F)\) and maps to \(z\).

## An invariant measure on the orbit

`twistedCentralizerReductive` supplies the closed embedding of the connected
reductive group \(J=Z^\circ\). In `TwistedMass.of_jordan` write \(f\) for
the map on rational points and choose \(z_0\) with \(f(z_0)=z\).
The proof uses the construction in `EquisingularJRaoProof` up to the point
where it produces an ambient measure. It requires no prior choice of an
orbital measure for \(x\).

`raoLogarithm` and `raoLieStructure` give a nilpotent logarithm \(X\) of
\(z_0\), an invariant nondegenerate symmetric form and, for \(X\ne0\), an
\(\mathfrak{sl}_2\)-triple. Use `raoCocharacter` for the triple and the
trivial cocharacter for \(X=0\). Let \(P\) be the corresponding dynamic
parabolic on rational points. `TwistedRao.density_data` and
`TwistedRao.orbit_measure` give a nonzero measure finite on compact sets,
carried by the \(f(P)\)-orbit of \(zs\), with the covariance required by
`TwistedAveraging.average`.

To apply this averaging theorem, fix a compact set \(S\) containing the
twisted conjugate of \(zs\) by \(g\). `OrbitalMass.rational_control` puts
the corresponding twisted conjugate of \(s\) in a compact set depending
only on \(S\) and the fixed data. By `semisimpleOrbitProper`, this bounds
the image of \(g\) in \(f(J(F))\backslash G\) by a compact set.
The compactness of \(P\backslash J(F)\) and `TwistedRao.shrink_compact`
then give a compact set in \(G\) meeting every such coset \(f(P)g\).
Averaging produces a nonzero invariant measure \(N\) on \(G\), finite
on compact sets and carried almost everywhere by the twisted orbit of \(x\).

## Compatibility and finiteness

`TwistedMass.of_invariant` uses the continuous injective orbit map
\(e:H\backslash G\to G\). It is a measurable embedding by the topological
properties of the quotient. Pulling \(N\) back along \(e\) gives a regular
measure \(\nu\) with \(e_*\nu=N\), since the range has full measure.
Equivariance and injectivity of pushforward give right invariance of \(\nu\).

`TwistedMass.normalize` lifts \(\nu\) to a right invariant measure \(\rho\)
on \(G\) by integrating first over \(H\) with inverse Haar measure.
A compactly supported continuous function on the quotient with nonzero
integral lifts to one on \(G\) with the same integral. Thus \(\rho\ne0\).
Uniqueness of right Haar measure and the two-sided invariance of the source
Haar measure \(dg\) give left invariance of \(\rho\) and \(dg=c\rho\) for
a finite positive scalar \(c\).

For \(h\in H\), replacing the lifted function \(u(g)\) by \(u(hg)\)
preserves its integral against \(\rho\) and multiplies its subgroup
average by the modular character of \(H\) at \(h^{-1}\). The nonzero
integral forces this character to be trivial. Inverse Haar measure on
\(H\) is therefore also left invariant. The lift identity, extended from
real to complex test functions, gives quotient compatibility for \(c\nu\).
Finally \((c\nu)(e^{-1}K)=cN(K)<\infty\) for every compact \(K\).
