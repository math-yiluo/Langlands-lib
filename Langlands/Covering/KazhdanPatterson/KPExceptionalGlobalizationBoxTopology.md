# Openness of the local box subgroups

The module `KPExceptionalGlobalizationLocalBox` defines, at a place
\(v\) of a number field \(K\) containing a primitive \(n\)-th root of
unity, the box subgroup `kpLocalBoxSubgroup` of the local factor of the
Kazhdan–Patterson adelic cover over a subgroup \(B\) of diagonal tuples
on which the torus pairing \(\langle\ ,\ \rangle_c\) of the place
pairing vanishes. As there, the box subgroup is built under the
hypothesis `hcoeff` that the Steinberg kernel maps \(\rho_v\) send each
coroot defect \(D_\alpha(a,b)\) to \(H_v(a,b)^{-1}\). This module shows
that the box subgroup is open in the preimage of the diagonal torus,
for any topology on the local cover making it a topological group whose
projection to \(\mathrm{GL}_r(K_v)\) is a local homeomorphism, as soon
as \(B\) contains the \(2n\)-th powers of a neighbourhood of the
identity.

## Power maps

- `image_pow_mem_nhds_one_of_normed`: over a complete nontrivially
  normed field \(L\) in which \(m\) is invertible, the \(m\)-th power map
  of \(L^\times\) sends neighbourhoods of \(1\) to neighbourhoods of
  \(1\). The map \(x\mapsto x^m\) has strict derivative \(m\ne0\) at
  \(1\), so it maps the neighbourhood filter of \(1\) in \(L\) onto that
  of \(1\) (`HasStrictDerivAt.map_nhds_eq`); the inclusion of the units
  is an open map (`Units.isOpenMap_val`) and continuous, which transfers
  the statement to \(L^\times\).
- `image_pow_mem_nhds_one_pi`: the same property passes to finite
  products, using product neighbourhoods.
- `exists_one_lt_norm_finitePlaceCompletion`: the completion at a finite
  place has an element of norm larger than \(1\), namely the inverse of
  a nonzero element of the prime ideal. So the completion is a
  nontrivially normed field. At an infinite place the element \(2\) has
  norm \(2\).
- `natCast_ne_zero_placeCompletion`: a nonzero natural number stays
  nonzero in each completion, since \(K\) embeds in it.
- `image_pow_mem_nhds_one_placeCompletion`: for \(m\ne0\), in every
  completion \(K_v\) the \(m\)-th power map of \(K_v^\times\) sends
  neighbourhoods of \(1\) to neighbourhoods of \(1\).

## Diagonal embedding

- `diagonalUnits_eq_diagonalMatrixUnits`: the two diagonal embeddings of
  unit tuples into the general linear group used in the Library agree.
- `continuous_diagonalUnits`: the diagonal embedding is continuous over
  a topological ring, since both a matrix and its inverse have
  continuous entries.

## The box subgroup

`isOpen_kpLocalBoxSubgroup`: let the local cover \(E_v\) carry a
topology making it a topological group, with projection \(p\) to
\(\mathrm{GL}_r(K_v)\) a local homeomorphism, and let \(B\) satisfy
`IsKPPlacePairingTrivial` and contain \(\theta^{2n}\) for all \(\theta\)
near \(1\). Then the box subgroup, viewed as a subgroup of the preimage
`kpLocalTorusPreimage` of the diagonal torus, is open in the relative
topology.

Proof. It suffices to find a neighbourhood of \(1\) in the torus
preimage inside the box subgroup. Choose a local homeomorphism chart
\(\varphi\) of \(p\) at \(1\), and let \(\Psi(\theta)=
\varphi^{-1}(\operatorname{diag}\theta)^{2n}\), continuous at
\(\theta=1\) with \(\Psi(1)=1\). The set \(N\) of tuples \(\theta\) with
\(\operatorname{diag}\theta\) in the target of \(\varphi\), \(\Psi(\theta)\)
in its source and \(\theta^{2n}\in B\) is a neighbourhood of \(1\), so
its image under \(\theta\mapsto\theta^{2n}\) is a neighbourhood of
\(1\). Its preimage under the continuous torus coordinates
(`continuous_kpLocalTorusCoordinates`), intersected with the source of
\(\varphi\), is a neighbourhood \(U\) of \(1\) in the torus preimage.

For \(x\in U\), write its coordinates as \(\theta^{2n}\) with
\(\theta\in N\). Both \(x\) and \(\Psi(\theta)\) lie in the source of
\(\varphi\) and project to \(\operatorname{diag}\theta^{2n}\), so
\(x=\Psi(\theta)=\bigl(\varphi^{-1}(\operatorname{diag}\theta)^2\bigr)^n\)
by injectivity of \(\varphi\) on its source. The element
\(\varphi^{-1}(\operatorname{diag}\theta)^2\) lies over
\(\operatorname{diag}\theta^2\), and
\(\langle\theta^2,\theta^2\rangle_c^{\binom n2}
=\langle\theta,\theta\rangle_c^{4\binom n2}=1\), because the pairing
takes values in \(\mu_n\) and \(4\binom n2=2n(n-1)\). Since
\((\theta^2)^n=\theta^{2n}\in B\), the power principle
`pow_mem_kpLocalBoxSubgroup` puts \(x\) in the box subgroup. Using
\(\theta^2\) in place of \(\theta\) removes any condition on
\(\langle\theta,\theta\rangle_c\).

## Origin

This is an auxiliary topological statement, derived here, used to
glue the local box subgroups into a subgroup of the adelic cover whose
intersection with the preimage of the diagonal torus is open in that
preimage, when globalizing exceptional central characters of
Kazhdan–Patterson covers.
