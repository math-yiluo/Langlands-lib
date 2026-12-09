# Proof of the existence of levels, splittings and topologies for the number field covers

The theorem `kpNumberFieldCoverTopology` proves `KPNumberFieldCoverTopologyStatement` (module
`Langlands.Covering.KazhdanPatterson.KPNumberFieldCoverTopologyStatement`).

**Statement.** Let \(K\) be a number field containing a primitive \(n\)-th root of unity, \(r\) a
rank, \(c\in\mathbb Z\), and \(\rho_w\) homomorphisms on the central kernels of the type A
Steinberg projections at the places \(w\) of \(K\), sending every torus defect at \((a,b)\) to the
inverse of the place pairing `WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b`. For a finite
place \(v\) and local splitting data `Dv` of the local cover `kpFinitePlaceLocalCocycle` at \(v\),
there are subgroups \(J_w\) of \(\mathrm{SL}_{r+1}(K_w)\), equal to the integral points at the tame
places, homomorphic sections \(s_w\) of the pushout covers over them, and topologies \(\tau_w\) on
the factors of the adelic cocycle data `kpNumberFieldAdelicCocycleData`, such that every factor is
a topological group, the lifted levels are open at almost all places, every projection to
\(\mathrm{GL}_r(K_w)\) is a local homeomorphism, and `kpFinitePlaceCoverEquiv` at \(v\) is a
homeomorphism onto the local cover with the topology of `Dv`. These are the data of §II of
D. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), source ID
`kazhdan-patterson-1984-metaplectic-forms`, where the splitting at the places prime to \(n\) is their
Proposition 0.1.2.

## Levels and splittings

`WeilHilbertSymbol.exists_kpNumberFieldLevelSplitting hζ hc ρ hcoeff w` gives, for one place
\(w\), a subgroup \(J_w\) and a section \(s_w\) over it with \(J_w\) the integral points when \(w\)
is tame:

- at a tame place, which is finite (`kpNumberFieldTamePlaces` contains only finite places
  \(w\) with \(|n|_w=1\)), \(J_w=\mathrm{SL}_{r+1}(\mathcal O_w)\) with the section of
  `exists_kpFinitePlaceTameSplitting` (module
  `Langlands.Covering.KazhdanPatterson.KPNumberFieldTameSplittings`);
- at the other places \(J_w=\{1\}\) with the trivial section.

`choose` turns these into the families `J`, `s`, `hJ`, `hs`.

## Topologies

- At a finite place `.inl w`, \(\tau\) is `kpFiniteTopology hζ c hc ρ hJ s hs hcoeff v Dv w`
  (module `Langlands.Covering.KazhdanPatterson.KPNumberFieldFiniteTopologies`):
  `kpFiniteTopology_properties` gives the group topology and the local homeomorphism, and
  `kpFiniteTopology_isHomeomorph` the homeomorphism at \(v\).
- At an infinite place `.inr w`, \(\tau\) is the topology of `exists_kpInfinitePlaceTopology`
  (module `Langlands.Covering.KazhdanPatterson.KPNumberFieldInfiniteTopologies`), chosen by
  `Classical.choose`, with its two properties.

**Openness of the lifted levels.** Almost every place is tame
(`eventually_kpNumberFieldTamePlaces`) and different from `.inl v`
(`Filter.eventually_cofinite_ne`). Such a place is finite, and there the lifted level is open by
`kpFiniteTopology_isOpen_liftedLevel`.

## Supporting modules

- `Langlands.Covering.BrylinskiDeligne.KubotaIntegralSplitting`: Kubota's splitting of his
  \(\mathrm{SL}_2\) cover over the integral points.
- `Langlands.Covering.KazhdanPatterson.RankOnePushoutIntegralSplitting`: the rank-one Steinberg
  pushout splits over \(\mathrm{SL}_2(\mathcal O)\), by comparison with Kubota's cover.
- `Langlands.Covering.KazhdanPatterson.KPNumberFieldTameSplittings`: splittings over
  \(\mathrm{SL}_{r+1}(\mathcal O_w)\) at the tame places for every \(r\).
- `Langlands.Covering.KazhdanPatterson.KPNumberFieldFiniteTopologies` and
  `Langlands.Covering.KazhdanPatterson.KPNumberFieldInfiniteTopologies`: the topologies.
