# Open splittings realizing a given cover topology

`LocalSplitData π` (module `LocalSplitTopology`) packages a splitting of a homomorphism
\(\pi : E \to G\) over an open subgroup of \(G\), together with the condition that conjugation keeps
the lifted elements near \(1\); such data define a group topology `LocalSplitData.topology` on
\(E\). This module proves the converse direction: every group topology on \(E\) for which \(\pi\) is
a local homeomorphism arises in this way, provided \(G\) is a nonarchimedean group. It then applies
this to the local factors at finite places of the number field cover of
\(\mathrm{GL}_r(\mathbb A_K)\) of Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHES 59
(1984)), where the local factor of the adelic cocycle data is identified with the
local cover \(\sigma_v\) = `WeilHilbertSymbol.kpFinitePlaceLocalCocycle` by the group isomorphism
\(\Phi_v\) = `WeilHilbertSymbol.kpFinitePlaceCoverEquiv` from the extension of the local factor
onto the extension of \(\sigma_v\).

## Results

- `LocalSplitData.exists_topology_eq π τ hτ hπ`: let \(G\) be a nonarchimedean topological group,
  \(\pi : E \to G\) a homomorphism of groups and \(\tau\) a topology on \(E\) making it a
  topological group (`hτ`) for which \(\pi\) is a local homeomorphism (`hπ`). Then there are local
  splitting data `D : LocalSplitData π` with `D.topology = τ`.
- `exists_kpFinitePlaceLocalSplitData_isHomeomorph v hπ`: on the number field cover
  \(D_0\) = `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` and a finite place
  \(v\) (a height one prime of \(\mathcal O_K\)), suppose the local factor
  `(D₀).localCocycle (.inl v)` carries a topology making its extension a topological group and its
  projection to \(\mathrm{GL}_r(K_v)\) a local homeomorphism. Then there are local splitting data
  `Dv : LocalSplitData (projection σv)` for the local cover \(\sigma_v\) such that \(\Phi_v\) is a
  homeomorphism from the local factor with its given topology to the extension of \(\sigma_v\)
  with the topology `Dv.topology`; its inverse carries the extension of \(\sigma_v\) to the local
  factor.

## Proofs

`LocalSplitData.exists_topology_eq`. Since \(\pi\) is a local homeomorphism it is injective on an
open neighbourhood \(W\) of \(1\), and `exists_openSubgroup_subset_of_isLocalHomeomorph` (module
`KPAdelicTorusLocalTopology`) gives an open subgroup \(U \subseteq W\) of \(E\). Its image
\(B = \pi(U)\) is an open subgroup of \(G\) because \(\pi\) is an open map, and \(\pi\) restricts to
a group isomorphism \(U \cong B\). The inverse, followed by the inclusion \(U \subseteq E\), is a
homomorphism \(s : B \to E\) with \(\pi \circ s = \mathrm{id}\) and \(s(\pi(y)) = y\) for
\(y \in U\).

The lift \(s\) tends to \(1\) at \(1\) for \(\tau\): for an open \(N' \ni 1\) of \(E\), the set
\(\pi(U \cap N')\) is open in \(G\), contains \(1\), and \(s\) maps its points of \(B\) into \(N'\)
by injectivity of \(\pi\) on \(U\). Hence for every \(x \in E\) the map
\(u \mapsto x\,s(u)\,x^{-1}\) tends to \(1\), so the points of \(B\) it sends into \(U\) form a
neighbourhood of \(1\), and these are lifted by \(s\) to the conjugates, which is the condition
`conjugate_range`. This defines `D : LocalSplitData π` with base \(B\) and lift \(s\).

Both `D.topology` and \(\tau\) are group topologies, so by `IsTopologicalGroup.ext` it suffices to
compare the neighbourhood filters of \(1\). By `LocalSplitData.nhds_one_eq_map_lift` the filter
for `D.topology` is the image under \(s\) of the neighbourhood filter of \(1\) in \(B\). This image
is at most the \(\tau\)-filter by the limit just shown. Conversely, for a set \(N\) whose preimage
under \(s\) is a neighbourhood of \(1\) in \(B\), the elements \(y \in U\) with
\(\pi(y) \in s^{-1}(N)\) form a neighbourhood of \(1\) in \(U\) by continuity of \(\pi\), hence a
\(\tau\)-neighbourhood of \(1\) in \(E\) because \(U\) is open, and they lie in \(N\) since
\(s(\pi(y)) = y\).

`exists_kpFinitePlaceLocalSplitData_isHomeomorph`. The group \(\mathrm{GL}_r(K_v)\) is
nonarchimedean (`LocalFieldTopology.generalLinear_nonarchimedean`). Transporting the given topology
of the local factor along \(\Phi_v^{-1}\) (`induced_mulEquiv_topology`, module
`KPNumberFieldFiniteTopologies`, with the compatibility of projections
`kpFinitePlaceCoverEquiv_symm_right` from module `KPExceptionalLongResiduePlacePlumbing`) gives a
group topology on the extension of \(\sigma_v\) for which its projection is a local homeomorphism
and \(\Phi_v^{-1}\) is a homeomorphism onto the local factor. The first result realizes this
topology as `Dv.topology` for some `Dv`, and \(\Phi_v\), the inverse of the homeomorphism
\(\Phi_v^{-1}\), is a homeomorphism for it.
