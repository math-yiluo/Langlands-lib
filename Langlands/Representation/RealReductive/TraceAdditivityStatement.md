# Additivity of integrated traces

`Langlands.RealReductive.TraceAdditivityStatement R` is S8.5 of the
[real reductive group design](../../../notes/representation/real-reductive-groups-design.md).
It takes a linear real reductive group of inner type, a Haar measure on \(G\), and a
test function \(f\in C_c^\infty(G)\). In Lean, the full group is the top subgroup for
`HasTraceOn`, and smoothness is for the exponential charts of `R`.

For an admissible Hilbert representation \(V\) with trace-class integrated operator
\(\pi_V(f)\), the statement gives traces on any closed invariant subspace \(W\) and its
quotient \(V/W\). Their sum equals the trace on \(V\). The sequence is expressed by
bounded \(G\)-intertwiners \(W\to V\to Q\), with injective first map, surjective second
map, and image equal to kernel. This identifies the copy of \(W\) with a closed subspace
and \(Q\) with the Hilbert quotient up to continuous equivalence.

The second assertion compares the traces of infinitesimally equivalent admissible
representations when their integrated operators are trace class. Infinitesimal
equivalence is the isomorphism of their compatible Harish-Chandra modules. The last
assertion gives an additive homomorphism `grothendieckGroup R` \(\to\mathbb C\) at each
fixed \(f\), evaluating on the module class of an admissible finite-length realization
as its trace whenever that trace is given.

Knapp, *Representation Theory of Semisimple Groups* (1986), Proposition 10.5 and its
proof, printed p. 336, express the trace through the finite-dimensional compressions to
the compact types. Their matrix coefficients are preserved under infinitesimal
equivalence. In the invariant-subspace setting each compression has block triangular
form, so the diagonal blocks contribute the traces of the subspace and quotient.
Knapp's correspondence between closed invariant subspaces and submodules of the
\(K\)-finite vectors is in §VIII.3, from printed p. 209. The statement uses the
inner-type setting of the design, where the maximal compact subgroup meets each
component.
