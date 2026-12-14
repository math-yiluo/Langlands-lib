# Finite test products on a cuspidal closure

Let $S$ be a cuspidal operator realization for $\mathrm{GL}_{r+1}$ trivial on
the split centre. At each finite place, `kpLinearTestPlace` transports the
local group from the absolute value completion through the inverse of a
specified topological field isomorphism and inserts it in the adelic group.
`kpLinearClosureTestProduct` is the ordered product (`Finset.univ.toList`)
of the integrated Schwartz–Bruhat tests at a finite set $V$ of such places,
acting on the Hilbert closure of $S$ with the given local Haar measures.

Suppose $\tau_v$ are irreducible admissible representations whose transports
are local components of $S$ for $v\in V$. Let $L$ be a bounded operator on
this closure commuting with the indicated local actions. Assume the products
$T(f)L$ are trace class for every tuple of tests and at least one has nonzero
trace. Then `exists_kpLinearClosureTestProduct_factor` gives a single
$b\ne 0$ such that
$$
  \operatorname{tr}(T(f)L)=b\prod_{v\in V}\Theta_{\tau_v}(f_v).
$$

The proof uses the dense intertwiner for `kpLinearClosureAction`. If two
continuous operators agree on each occurrence of $\tau_v$, the kernel of
their difference composed with the dense intertwiner contains the ranges of
all algebraic intertwiners from the transported representation. The local
component hypothesis makes their span the full realization, so continuity
gives equality on its closure. The topological field isomorphisms give
continuous local orbits and distinct adelic insertions commute. These facts
allow application of `exists_kpFiniteTestProduct_trace`. The one nonzero
trace rules out a zero coefficient.
