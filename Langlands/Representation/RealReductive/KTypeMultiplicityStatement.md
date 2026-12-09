# Multiplicities of compact types

`Langlands.RealReductive.KTypeMultiplicityStatement R` states the first two parts of S8.6
of the [real reductive group design](../../../notes/representation/real-reductive-groups-design.md).
It applies to the Harish-Chandra pair \((\mathfrak g_{\mathbb C}, K)\) of any
`RealReductiveGroup`. A type is a continuous irreducible matrix representation \(\tau\)
of \(K\). For an admissible module \(X\), the space \(\operatorname{Hom}_K(\tau,X)\) is
finite-dimensional, and its complex dimension is the integer \(n_\tau(X)\).

1. For a short exact sequence \(0\to X\to Y\to Z\to 0\) of admissible
   \((\mathfrak g_{\mathbb C},K)\)-modules, \(n_\tau(Y)=n_\tau(X)+n_\tau(Z)\).
   On finite-length modules, the proposition asserts an additive homomorphism from
   `grothendieckGroup R` to \(\mathbb Z\) with value \(n_\tau(X)\) at the class of \(X\).
2. If two admissible modules have equal multiplicities for every \(\tau\), their
   underlying \(K\)-representations admit a \(K\)-equivariant complex-linear isomorphism.

Wallach, *Real Reductive Groups I* (1988), §§3.3.1–3.3.4, printed pp. 80–81, supplies
the isotypic decomposition of a \((\mathfrak g,K)\)-module and the finiteness condition
on \(K\)-intertwiners. The decomposition into copies of each irreducible compact
type comes from Lemmas 1.4.7–1.4.8, printed p. 28. Each isotypic component is preserved
by \(K\)-maps, and the short exact relations in the Grothendieck group express additivity
of the resulting multiplicities. Knapp, *Representation Theory of Semisimple Groups*
(1986), §VIII.2, printed p. 205, uses the same dimensions as multiplicities.
