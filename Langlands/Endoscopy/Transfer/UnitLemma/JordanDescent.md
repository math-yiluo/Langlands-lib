# Twisted unit descent to the Lie algebra of the connected centralizer

`JordanDescentStatement` is the step of Waldspurger, *L'endoscopie
tordue n'est pas si tordue*, §§5.5, 5.7(i), 5.8, that precedes the
splitting of the Lie lattice into its central and simply connected
summands. It combines the integral fixed group and logarithm results
with the integration in stages of `OrbitalDescentStatement`.

Let \(p\) be a strongly regular point in the rational twisted source
chart with topological Jordan decomposition \(p=g\xi\). Here \(g\) is
topologically unipotent and the commuting factor \(\xi\) has order
prime to the residue characteristic in a realization in an overgroup.
The assumptions include characteristic zero, `WaldspurgerGroupBound`
on \(G\), a reductive integral model giving the source level \(K\),
\(\xi\in\widetilde K\), and extension of its adjoint action to an
automorphism of the integral model.

For any presentation \(k:C\to G\) of the connected fixed group of this
action, the conclusion supplies

* connected reductivity and the same form of the group bound for \(C\),
* a reductive integral model \(N\) with a closed subgroup map into the
  given model, with \(N(\mathfrak o)=k^{-1}(K)\) on points,
* the unique topologically nilpotent logarithm \(X\) in \(\mathfrak c(F)\)
  with \(k(\exp X)=g\), integral exactly when \(g\in K\),
* injectivity on rational points, containment of the neutral centralizer
  points \(Z=G_p(F)\) in \(H=k(C(F))\), and stabilization of \(X\) by \(Z\).

`imageAdjoint` transports the adjoint action of \(C(F)\) to \(H\).
With \(\omega|_Z=1\), Haar measures giving \(K\) and \(H\cap K\) mass
one, identical Haar measures on the two copies of \(Z\), and the
compatible quotient measures, the assertion is

\[
\int_{Z\backslash G(F)}\omega(a)1_{\widetilde K}(a^{-1}p a)\,da
 = \int_{Z\backslash H}\omega(h)1_{\operatorname{Lie}(N)(\mathfrak o)}
       (\operatorname{Ad}(h^{-1})X)\,dh .
\]

The right side is absolutely convergent. The two integrals here are
before discriminant normalization. The formula uses the full Lie lattice,
so the derivation from the lattice criterion of `Weighted.JordanUnitStatement`
does not require a splitting or a transfer factor. The existence of the
given Jordan decomposition and the extension of the adjoint action to the
integral model are separate inputs.
