# The Chevalley–Eilenberg differential as an alternating map

The Library defines the Chevalley–Eilenberg differential
`chevalleyEilenbergDifferential π q f` of an alternating \(q\)-linear map \(f\) on a Lie
algebra \(L\) with values in a representation \(\pi\) as a function of \(q+1\) arguments:
\[
(df)(x_0,\dots,x_q)=\sum_j(-1)^j\pi(x_j)f(\dots,\widehat{x_j},\dots)
+\sum_j\sum_{i<j}(-1)^j f(x_0,\dots,x_{i-1},[x_i,x_j],x_{i+1},\dots,\widehat{x_j},\dots).
\]
This file writes this function as an alternating map when \(2\) is invertible in the base ring.

`chevalleyEilenbergAlternating π q f` is built from Mathlib's alternatization
`AlternatingMap.alternatizeUncurryFin`. The action terms alternatize the linear map
`ceActionTerm`, \(y\mapsto\pi(y)\circ f\). In degree zero they are the whole differential. In
positive degrees the differential is the alternatized action term minus one half of the twice
alternatized bilinear map `ceBracketTerm`, \((a,b)\mapsto f([a,b],\cdot)\). Alternatizing twice
counts each pair of positions once for each order, and antisymmetry of the bracket makes the
two contributions equal, so the twice alternatized map has value
\[
\sum_{i<j}2(-1)^{i+j-1}f([x_i,x_j],x_0,\dots,\widehat{x_i},\dots,\widehat{x_j},\dots,x_q)
\]
(`AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_apply`). The bracket
terms of the differential are
\(\sum_{i<j}(-1)^{i+j}f([x_i,x_j],x_0,\dots,\widehat{x_i},\dots,\widehat{x_j},\dots,x_q)\), as
in Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition, I.1.1, formula (2), printed p. 7. They are therefore minus one half of
the twice alternatized map. For example, in degree one with \(\pi=0\) the twice alternatized
map has value \(2f([x_0,x_1])\) and the differential has value \(-f([x_0,x_1])\).
`chevalleyEilenbergAlternating_apply` identifies the values with the Library's differential.
The Library's bracket sum, which inserts \([x_i,x_j]\) at position \(i\) and removes \(x_j\),
is first rewritten by `sum_update_removeNth_eq_neg_sum_vecCons`
(`Langlands.LinearAlgebra.AlternatingBracketSum`) as the negative of the sum with the bracket
in the first position. `coe_chevalleyEilenbergAlternating` states the equality of functions.

`mem_relativeCochains_of_differential` is Cartan's criterion for relative cochains. Suppose
that \(f\) vanishes when one argument lies in the subalgebra \(\mathfrak k\) and that \(df\)
vanishes when its first argument lies in \(\mathfrak k\). For \(y\in\mathfrak k\) the second
hypothesis, evaluated at \((y,x_1,\dots,x_q)\), gives
\(\pi(y)f(x)-\sum_i f(x_1,\dots,[y,x_i],\dots,x_q)=0\) once the terms containing \(f(y,\dots)\)
are removed by the first hypothesis. This is the \(\mathfrak k\)-equivariance in the
definition of `relativeCochains`. It is the identity \(\theta(y)=d\,\iota(y)+\iota(y)\,d\) of
Cartan applied to such \(f\), as used for the relative complex in Borel–Wallach, *Continuous
Cohomology, Discrete Subgroups, and Representations of Reductive Groups*, second edition,
I.1.1, formula (5), printed p. 7, and I.5.1. The proof uses `chevalleyEilenbergDifferential_cons` and moves the bracket
into position with `AlternatingMap.map_insertNth`.
