# Hecke Hom spaces into a locally finite direct sum

A representation that is an arbitrary (not necessarily finite) direct sum of
irreducible admissible representations, such as a space of automorphic forms
or its relative Lie algebra cohomology, has a level Hecke multiplicity of each
irreducible admissible \(\pi\): the dimension of
\(\operatorname{Hom}_{\mathcal H(J)}(\pi^J, Y^J)\) is the number of summands
equivalent to \(\pi\), provided this number is finite. The file proves this for
decompositions given by explicit inclusions and projections, and provides the
constructions of such decompositions that are needed to apply it.

## Statements

* `LocallyFiniteDecomposition R Y N`: linear maps \(i_t : N_t\to Y\) and
  \(p_t : Y\to N_t\) for \(t\) in an arbitrary index type, with
  \(p_t i_t = 1\), \(p_s i_t = 0\) for \(s\ne t\), and such that every \(y\)
  has a finite set \(S\) of indices outside of which \(p_t y = 0\) and with
  \(y = \sum_{t\in S} i_t p_t y\). `sum_eq_of_support_subset` extends the last
  identity to every finite set containing the support of \(y\), and
  `inclusion_projection_mem_iSup` says that the ranges of the \(i_t\) span
  \(Y\).
* `projection_comp_of_inclusion_comp`: if \(f\, i_t = i_t\, g_t\) for every
  \(t\), then \(p_t f = g_t\, p_t\).
* `ofSpan`: maps with \(p_t i_t = 1\), \(p_s i_t = 0\) for \(s\ne t\) and
  ranges of the \(i_t\) spanning \(Y\) form a decomposition.
* `sigma`: refining each summand \(N_t\) by a decomposition into the
  \(M_{t,c}\) gives a decomposition of \(Y\) indexed by the pairs
  \((t,c)\), with inclusions \(i_t\circ i'_{t,c}\) (`sigma_inclusion`).
* `ofBasis`: a basis \(b\) of \(Y\) whose index set is identified by \(e\)
  with \(\Sigma_t I_t\), together with bases \(b_t\) of the \(N_t\) indexed by
  the \(I_t\), gives the decomposition whose inclusion of \(N_t\) sends
  \(b_t(i)\) to \(b(e^{-1}(t,i))\) (`ofBasis_inclusion_basis`).
* `inclusionIntertwining`, `projectionIntertwining`: for representations of a
  group \(G\), if the inclusions intertwine the actions then so do the
  projections. `toFixedVectors` restricts such a decomposition to the
  \(H\)-fixed vectors, as modules over the level Hecke algebra of a subgroup
  \(H\).
* `homEquivPi`: for a decomposition of a module \(Y\) over a ring
  \(\mathcal H\) and a module \(M\) such that every \(\mathcal H\)-linear map
  \(M\to N_t\) vanishes for \(t\) outside a finite set \(S\),
  \(\operatorname{Hom}_{\mathcal H}(M, Y)\cong\prod_{t\in S}
  \operatorname{Hom}_{\mathcal H}(M, N_t)\), linearly over a commutative ring
  \(k\) acting compatibly.
* `finite_heckeHom_fixedVectors`: for admissible representations \(\pi,\tau\)
  of a topological group and a compact open level \(J\), the Hecke-linear maps
  \(\pi^J\to\tau^J\) form a finite-dimensional space.
* `finrank_heckeHom_fixedVectors_eq_card`: let \(Y\) be decomposed into
  irreducible admissible complex representations \(N_t\) by inclusions
  intertwining the group actions, let \(\pi\) be irreducible admissible with
  \(\pi^J\ne 0\), and let \(S\) be a finite set containing exactly the \(t\)
  with \(N_t\cong\pi\). Then
  \(\dim_{\mathbb C}\operatorname{Hom}_{\mathcal H(J)}(\pi^J, Y^J) = |S|\).

## Proofs

`ofSpan` proves the finite-support condition by induction on membership in
the span of the ranges (`Submodule.iSup_induction'`): for \(y = i_t x\) the
set \(\{t\}\) works by the two composition identities, and for a sum the union
of the two sets works. The statement is strengthened to all finite sets
containing the chosen one, so that the reconstruction identity survives
enlarging the set. `sigma` and `ofBasis` are instances of `ofSpan`; for
`ofBasis` the projection to \(N_t\) reads off the coordinates
\(b^*_{e^{-1}(t,i)}\) and the composition identities are checked on the basis
vectors \(b_t(i)\).

`projection_comp_of_inclusion_comp` writes \(y\) as the sum of the
\(i_s p_s y\) over a finite set containing \(t\) and applies \(p_t f\): only the
term \(s = t\) survives.

`toFixedVectors` uses the Library's `fixedVectorsHeckeMap`, which restricts an
intertwiner to the \(H\)-fixed vectors as a Hecke-linear map; the composition
identities and the finite sums are those of \(Y\), read on fixed vectors.

`homEquivPi` sends \(f\) to the family \(p_t\circ f\), \(t\in S\), with inverse
\(g\mapsto\sum_{t\in S} i_t\circ g_t\). One composite is the identity because
\(p_t\circ f = 0\) for \(t\notin S\), so `sum_eq_of_support_subset` applies to
each \(f(x)\); the other by the composition identities.

`finite_heckeHom_fixedVectors` embeds the Hecke-linear maps into the
\(\mathbb C\)-linear maps between the finite-dimensional spaces \(\pi^J\) and
\(\tau^J\).

`finrank_heckeHom_fixedVectors_eq_card` applies `homEquivPi` to
`toFixedVectors` with \(M = \pi^J\). The hypothesis of `homEquivPi` and the
dimension of each factor come from the Library's
`fixedVectorsHeckeHomDimension`: \(\operatorname{Hom}_{\mathcal H(J)}(\pi^J,
N_t^J)\) has dimension \(1\) if \(N_t\cong\pi\) and \(0\) otherwise. The
dimension of the finite product is the sum of these, which is \(|S|\).
