# Extending basic invariants to a larger field

The incidence argument of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §5.7, proof of Proposition 5.7.2, p. 103, considers the evaluation
of global sections at moving points of the curve. To use a finite jet
space defined over a fixed field $K$, one needs compatible coordinates
on the quotient after passing to a larger field $\Omega$. The following
algebraic statement isolates this use of scalar extension.

For a root datum with finite Weyl group and finite free character lattice,
fix a field map $\varphi:K\to\Omega$ and basic invariants $F$ over $K$.
`CompatibleGenerators φ F G` means that, in every integral basis of the
character lattice, each polynomial of $G$ is obtained from the corresponding
polynomial of $F$ by applying $\varphi$ to its coefficients.

`GeneratorExtensionStatement` asserts the existence of such $G$ with the
same degrees as $F$. For every compatible $G$, the map `invariantScalarMap`
sends the invariant given by a polynomial $p$ in $F$ to the invariant given
by the coefficientwise extension of $p$ in $G$. This is the generator form
of flat scalar extension for the invariant ring. Both systems are full
polynomial presentations, as specified by `ToralGenerators`.
