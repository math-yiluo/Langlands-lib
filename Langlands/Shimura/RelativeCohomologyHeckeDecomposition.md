# Relative cohomology of a spectral decomposition, with a commuting group action

In Matsushima's formula a space of automorphic forms \(V\) is a direct sum
\(\bigoplus_t N_t\otimes U_t\) of tensor products of a \((\mathfrak g,K)\)-module
\(N_t\) (the archimedean component) and a representation \(U_t\) of a group
\(G\) acting on \(V\) and commuting with \(K\) and \(\mathfrak g\) (the finite
adelic component). With coefficients tensored with a further module \(E\), the
relative Lie algebra cohomology is then
\(H^q(\mathfrak g,K;V\otimes E)\cong\bigoplus_t H^q(\mathfrak g,K;N_t\otimes E)
\otimes U_t\) as a representation of \(G\). The file proves this, for
finite-dimensional \(\mathfrak g\) and finite-dimensional
\(X_t = H^q(\mathfrak g,K;N_t\otimes E)\), in the form needed to compute Hecke
multiplicities: \(H^q(\mathfrak g,K;V\otimes E)\) is decomposed into
\(\dim X_t\) copies of each \(U_t\), with inclusions intertwining the actions of
\(G\).

## Statements

The data are linear maps \(\Psi_t : N_t\otimes U_t\to V\), \(t\) in an arbitrary
index type, which are injective, whose ranges form an internal direct sum of
\(V\), and which intertwine \(\rho_{N_t}(k)\otimes 1\) with \(\rho(k)\) for
\(k\in K\) and \(\pi_{N_t}(x)\otimes 1\) with \(\pi(x)\) for \(x\in\mathfrak g\)
(hypotheses `hinj`, `hint`, `hΨK`, `hΨL`).

* `LocallyFiniteDecomposition.ofLinear`: a locally finite decomposition of
  \(V\) as a vector space (`Shimura.LevelHecke.LocallyFiniteDecomposition`)
  whose inclusions intertwine the actions of \(K\) and \(\mathfrak g\) is a
  decomposition of coefficient modules
  (`HarishChandraPair.LocallyFiniteDecomposition`); the projections intertwine
  as well.
* `tensorBasisDecomposition b`: the decomposition of \(N\otimes U\) into copies
  of \(N\) along a basis \(b\) of \(U\), with inclusions \(n\mapsto n\otimes
  b_c\) (`tensorBasisDecomposition_inclusion`).
* `internalDecomposition`: the decomposition of \(V\) into the
  \(N_t\otimes U_t\) with inclusions \(\Psi_t\)
  (`internalDecomposition_inclusion`).
* `spectralDecomposition`: the decomposition of \(V\) into copies of the
  \(N_t\), indexed by the pairs \((t,c)\) of an index and a vector \(u_c\) of
  the chosen basis of \(U_t\), with inclusions \(n\mapsto\Psi_t(n\otimes u_c)\)
  (`spectralDecomposition_inclusion_apply`).
* `evalIntertwiner t u`: the coefficient intertwiner \(n\mapsto\Psi_t(n\otimes
  u)\), linear in \(u\); `spectralDecomposition_inclusion` identifies the
  inclusions of `spectralDecomposition` with it.
* `evalCohomology q t x`: for \(x\in X_t\), the linear map
  \(U_t\to H^q(\mathfrak g,K;V\otimes E)\),
  \(u\mapsto(\Psi_t(-\otimes u)\otimes 1)_*x\).
* `dfinsuppBasis_apply`: the basis `DFinsupp.basis b` of a direct sum sends
  \((i,j)\) to the element with \(b_i(j)\) in the summand \(i\).
* `sigmaSigmaSwap`: the bijection \(((t,c),b)\mapsto((t,b),c)\) of iterated
  dependent pairs.
* `spectralCohomologyBasis`: the basis of \(H^q(\mathfrak g,K;V\otimes E)\)
  whose vector of index \(((t,c),b)\) is `evalCohomology q t x_b u_c` for the
  basis `Module.finBasis` \((x_b)\) of \(X_t\) and the chosen basis \((u_c)\)
  of \(U_t\) (`spectralCohomologyBasis_apply`).
* `tensorCohomologyHeckeDecomposition`: the decomposition of
  \(H^q(\mathfrak g,K;V\otimes E)\) into the summands \(U_t\), indexed by the
  pairs \((t,b)\) with \(b<\dim X_t\), whose inclusion of index \((t,b)\) is
  `evalCohomology q t x_b` (`tensorCohomologyHeckeDecomposition_inclusion`).
* `tensorCohomologyHeckeDecomposition_intertwining`: if a monoid \(G\) acts on
  \(V\) by \(\sigma_V\) commuting with \(\rho\) and \(\pi\), and on each \(U_t\)
  by \(\sigma_{U_t}\), with \(\Psi_t\circ(1\otimes\sigma_{U_t}(g)) =
  \sigma_V(g)\circ\Psi_t\), then the inclusions of
  `tensorCohomologyHeckeDecomposition` intertwine \(\sigma_{U_t}\) with the
  action `tensorCohomologyRepresentation` of \(G\) on
  \(H^q(\mathfrak g,K;V\otimes E)\), in which \(g\) acts by the map induced
  by \(\sigma_V(g)\otimes 1\).

## Proofs

`ofLinear` obtains the intertwining of the projections from
`projection_comp_of_inclusion_comp` of `LevelHeckeHomLocallyFinite`.
`tensorBasisDecomposition` and `internalDecomposition` are instances of
`ofSpan`. For the first, the projections are \(n\otimes u\mapsto b^*_c(u)\,n\),
and the pure tensors \(n\otimes u = \sum_c b^*_c(u)\, n\otimes b_c\) span. For
the second, the projection to \(N_t\otimes U_t\) is the \(t\)-th component of
the inverse of the isomorphism \(\bigoplus_t\operatorname{range}\Psi_t\cong V\)
followed by the inverse of \(\Psi_t\) on its range; the composition identities
are `DirectSum.IsInternal.ofBijective_coeLinearMap_of_mem` and its variant for
distinct indices. `spectralDecomposition` refines `internalDecomposition` by
the `tensorBasisDecomposition` of each summand (`LocallyFiniteDecomposition.sigma`)
and applies `ofLinear`, the intertwining of \(n\mapsto\Psi_t(n\otimes u_c)\)
being `hΨK` and `hΨL` evaluated at \(n\otimes u_c\).

`spectralCohomologyBasis` is the image of the basis `DFinsupp.basis` of
\(\bigoplus_{(t,c)} X_t\) under the isomorphism
`LocallyFiniteDecomposition.tensorCohomologyEquivDirectSum` of
`RelativeCohomologyLocallyFiniteSum` applied to `spectralDecomposition`; this
isomorphism needs \(\mathfrak g\) finite-dimensional, and the bases of the
\(X_t\) need them finite-dimensional. On the summand \((t,c)\) the isomorphism
is the map induced by the inclusion \(n\mapsto\Psi_t(n\otimes u_c)\) tensored
with \(E\) (`tensorCohomologyEquivDirectSum_lof`), which gives
`spectralCohomologyBasis_apply`.

`tensorCohomologyHeckeDecomposition` is `LevelHecke.LocallyFiniteDecomposition.ofBasis`
applied to `spectralCohomologyBasis`, the regrouping `sigmaSigmaSwap`, and the
chosen bases of the \(U_t\). Its inclusion of index \((t,b)\) and
`evalCohomology q t x_b` agree on the basis vectors \(u_c\) by
`ofBasis_inclusion_basis` and `spectralCohomologyBasis_apply`, hence agree.

For the intertwining, both sides applied to \(u\in U_t\) are maps induced on
cohomology: the left side by \(\Psi_t(-\otimes\sigma_{U_t}(g)u)\otimes 1\), the
right side, by `cohomologyMap_comp`, by the composite of
\(\Psi_t(-\otimes u)\otimes 1\) and \(\sigma_V(g)\otimes 1\). These coefficient
intertwiners agree on pure tensors \(n\otimes e\) by the hypothesis on
\(\Psi_t\) evaluated at \(n\otimes u\).
