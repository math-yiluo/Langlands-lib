# Twisted traces of compact open subgroup indicators

## Statement

`UnitTwistedTraceStatement` concerns the following data: a topological group
\(G\) that is Hausdorff, locally compact and totally disconnected, with its
Borel measurable structure; a Haar measure `μ` on \(G\); a complex
representation `ρ` of \(G\) on a vector space \(V\) with an admissibility
witness `hρ` (smooth, with finite-dimensional fixed vectors under every open
subgroup); an open subgroup \(K\) of \(G\) that is compact; and an arbitrary
linear endomorphism \(A\) of \(V\). No intertwining property of \(A\) is
assumed. The twisted trace `twistedDistribution μ ρ hρ A f` of a
Schwartz–Bruhat function \(f\) is the trace of the finite-rank operator
\(\rho(f)\circ A\), where \(\rho(f)=\int_G f(g)\rho(g)\,d\mu(g)\).

The statement has two parts, in the universes of \(G\) and \(V\).

1. If \(A\) fixes every \(K\)-fixed vector of \(V\), then the twisted trace
   of the indicator function of \(K\)
   (`TestFunction.subgroupIndicator K hK`) is
   \[\mu(K)\cdot\dim_{\mathbb C} V^K ,\]
   with \(\mu(K)\) the real number `μ.real K` and the dimension
   `Module.finrank ℂ (fixedVectors ρ K)`.
2. Let \(f\) be an element of the corner Hecke algebra
   `HeckeAlgebra.Corner μ K hK` of \(K\)-bi-invariant functions and let
   \(c\) be a complex number such that the corner action of \(f\) on
   \(V^K\) (`cornerAction`) is multiplication by \(c\). Then, with no
   condition on \(A\), the twisted trace of the test function underlying
   \(f\) is
   \[c\cdot\mu(K)^{-1}\cdot
     \operatorname{tr}\bigl(\rho(\mathbf 1_K)\circ A\bigr).\]

For \(A=\mathrm{id}\) these are statements about the ordinary character
distribution, by `twistedDistribution_one`.

## Proof

`unitTwistedTrace` proves the statement.

For part 1, the operator \(\rho(\mathbf 1_K)\) has range in \(V^K\)
(`integratedAction_mem_fixedVectors`), so the trace of
\(\rho(\mathbf 1_K)\circ A\) is the trace of its restriction to \(V^K\)
(`FiniteRankEnd.trace_eq_subspace`). On a fixed vector \(w\) one has
\(A w=w\) by hypothesis and \(\rho(\mathbf 1_K)w=\mu(K)w\)
(`integratedAction_subgroupIndicator_of_fixed`). The restriction is
therefore \(\mu(K)\) times the identity of the finite-dimensional space
\(V^K\), whose trace is \(\mu(K)\dim V^K\).

For part 2, `Hecke.integratedAction_corner_eq_smul_unit` gives
\(\rho(f)=c\,\rho(e_K)\) for the unit \(e_K\) of the corner algebra, and
the test function underlying \(e_K\) is \(\mu(K)^{-1}\mathbf 1_K\)
(`HeckeAlgebra.Corner.toHeckeAlgebra_one`). Hence
\(\rho(f)\circ A=\rho(\mathbf 1_K)\circ(c\,\mu(K)^{-1}A)\), and
`twistedDistribution_smul` moves the scalar out of the twisted trace.

## Provenance

This is an internal elementary computation with finite-rank operators; it
is not taken from a source. It is used for the places carrying unit or
spherical test functions in the comparison of spectral expansions of
Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of
the Trace Formula* (1989), Chapter 1, §6.3, printed pp. 54–57.
