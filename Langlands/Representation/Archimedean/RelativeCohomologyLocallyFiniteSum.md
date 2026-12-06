# Relative cohomology of a locally finite direct sum of coefficients

Relative Lie algebra cohomology \(H^q(\mathfrak g, K; V)\) commutes with
arbitrary direct sums of coefficient modules once \(\mathfrak g\) is
finite-dimensional. This is the standard fact used when the cohomology of a
space of automorphic forms is computed summand by summand from its spectral
decomposition, as in Matsushima's formula. The file proves it for
decompositions given by coefficient intertwiners, with no finiteness
assumption on the cohomology.

## Statements

* `cohomologyMap_mk_exists`: the map induced by a coefficient intertwiner \(f\)
  sends the class of a cocycle \(z\) to the class of the cocycle \(f\circ z\).
  `cohomologyMap_mk_eq_of_eqOn` and `cohomologyMap_mk_eq_self` follow: two
  intertwiners agreeing on the values of \(z\) have the same effect on its
  class, and one fixing those values fixes the class.
* `finite_compAlternatingMap_ne_zero`: if \(p_t : V\to N_t\) is a family of
  linear maps with \(\{t : p_t v\ne 0\}\) finite for every \(v\), and \(z\)
  is an alternating map on a finite-dimensional space \(L\) with values in
  \(V\), then \(p_t\circ z\ne 0\) for only finitely many \(t\).
* `LocallyFiniteDecomposition ρ π ρN πN`: coefficient intertwiners
  \(i_t : N_t\to V\) and \(p_t : V\to N_t\) for \(t\) in an arbitrary index
  type, with \(p_t i_t = 1\), \(p_s i_t = 0\) for \(s\ne t\), and such that
  every \(v\) has a finite set \(S\) outside of which \(p_t v = 0\) and with
  \(v=\sum_{t\in S} i_t p_t v\). `sum_eq_of_support_subset` extends the last
  identity to every finite set containing the support of \(v\).
* `LocallyFiniteDecomposition.cohomologySum`: the map
  \(\bigoplus_t H^q(\mathfrak g,K;N_t)\to H^q(\mathfrak g,K;V)\) that is the
  map induced by \(i_t\) on the \(t\)-th summand (`cohomologySum_lof`).
* `LocallyFiniteDecomposition.cohomologyEquivDirectSum`: for
  \(\mathfrak g\) finite-dimensional, this map is a linear isomorphism.
* `LocallyFiniteDecomposition.tensorRight`: tensoring every intertwiner with
  the identity of a further coefficient module \(E\) gives a locally finite
  decomposition of \(V\otimes E\) into the \(N_t\otimes E\).
* `LocallyFiniteDecomposition.tensorCohomologyEquivDirectSum`: hence
  \(\bigoplus_t H^q(\mathfrak g,K;N_t\otimes E)\cong H^q(\mathfrak g,K;V\otimes E)\),
  with the same description on summands
  (`tensorCohomologyEquivDirectSum_lof`).

## Proofs

`cohomologyMap_mk_exists` holds by definition of the induced map on the quotient of
cocycles by coboundaries.

For `finite_compAlternatingMap_ne_zero`, take a finite basis \(b\) of \(L\).
An alternating map is determined by its values on the tuples of basis
vectors (`Module.Basis.ext_alternating`), and there are finitely many such
tuples. So \(p_t\circ z\ne 0\) forces \(p_t\) to be nonzero on one of the
finitely many vectors \(z(b_{f(1)},\dots,b_{f(q)})\), and the set of such
\(t\) is a finite union of finite sets.

Injectivity of `cohomologySum`: the map induced by \(p_s\) composed with
`cohomologySum` is the projection to the \(s\)-th summand
(`cohomologyMap_projection_cohomologySum`). On a single summand \(t\) this is
the map induced by \(p_s i_t\), which is the identity for \(s=t\) and zero
otherwise, by functoriality of the induced maps (`cohomologyMap_comp`,
`cohomologyMap_id`) and their linearity in the intertwiner.

Surjectivity: let \(z\) be a cocycle. By `finite_compAlternatingMap_ne_zero`
the set \(S\) of \(t\) with \(p_t\circ z\ne 0\) is finite. The element
\(\sum_{t\in S}\) (class of \(p_t\circ z\) in the \(t\)-th summand) maps to
the class induced by the intertwiner \(\sum_{t\in S} i_t p_t\). This
intertwiner fixes every value \(z(x)\), since \(S\) contains the support of
\(z(x)\), so by `cohomologyMap_mk_eq_self` it fixes the class of \(z\).

For `tensorRight`, the identities \(p_t i_t=1\) and \(p_s i_t=0\) are checked
on pure tensors. For the finite support and the sum formula, the proof shows
by induction on tensors the stronger statement that every \(x\in V\otimes E\)
has a finite set \(S\) such that both properties hold for every finite
\(S'\supseteq S\); on a pure tensor \(v\otimes e\) the set \(S\) is the
support of \(v\), and for a sum one takes the union of the two sets.
