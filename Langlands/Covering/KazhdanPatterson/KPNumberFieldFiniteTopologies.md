# Cover topologies at the finite places of a number field

This module puts a group topology on the factor at each finite place of the adelic cocycle data
`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` of the Kazhdan–Patterson
covers over a number field \(K\), for arbitrary levels `J` and splittings `s` (equal to the integral
points at the places of `kpNumberFieldTamePlaces`). The topology at a chosen finite place \(v\) is
prescribed by local splitting data `Dv` of the local cover `kpFinitePlaceLocalCocycle`, and at the
other tame places the lifted level is open. These are the topologies used in §II of D. Kazhdan and
S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), source ID
`kazhdan-patterson-1984-metaplectic-forms`: the local covers carry the topology in which a
splitting over an open compact subgroup (Proposition 0.1.2 at the places prime to \(n\)) is a
homeomorphism onto an open subgroup.

## Transport of topologies

`induced_mulEquiv_topology e t ht hπ hl`: if \(e:E_1\simeq E_2\) is a group isomorphism, \(t\) a
group topology on \(E_2\) whose projection \(\pi_2\) to \(G\) is a local homeomorphism, and
\(\pi_1=\pi_2\circ e\), then the topology induced by \(e\) is a group topology on \(E_1\), \(\pi_1\)
is a local homeomorphism for it, and \(e\) is a homeomorphism.

## Local splitting data at every finite place

In the namespace `WeilHilbertSymbol`, with the hypotheses of `kpNumberFieldAdelicCocycleData` and
`hcoeff` (every torus defect goes to the inverse of the place pairing):

- `kpFinitePlace_powerMapOpenAtOne`: the \(n\)-th power map of \(\mathrm{GL}_r(K_w)\) maps the
  neighbourhood filter of the identity onto itself (`PowerMapOpenAtOne`, from
  `localFieldPowerMapOpenAtOne_generalLinear`).
- `integralSubgroup_le_adelicTameLinearLevel`: at a tame finite place the level of the adelic data
  is the integral linear group \(\mathrm{GL}_r(\mathcal O_w)\).
- `kpFiniteTameSplitData`: at a tame finite place, the level lift of the adelic data
  (`levelLift`), carried to the local cover by `kpFinitePlaceCoverEquiv`, is local splitting data
  over \(\mathrm{GL}_r(\mathcal O_w)\) (`LocalSplitData.ofPowerMapOpenAtOne`).
- `kpFiniteSplitData hζ c hc ρ hJ s hs hcoeff v Dv w`: the given data `Dv` at \(w=v\);
  `kpFiniteTameSplitData` at the other tame places; and at the remaining finite places the local
  splitting data of `exists_integral_localSplitData` (an open integral splitting, which needs
  `kpFinitePlaceKernelCharacter_defect`, hence `hcoeff`). `kpFiniteSplitData_self` and
  `kpFiniteSplitData_of_tame` record the first two cases.

## The topologies

- `kpFiniteTopology … v Dv w` is the topology on the factor at `.inl w` induced through
  `kpFinitePlaceCoverEquiv` from the topology of `kpFiniteSplitData … v Dv w`.
- `kpFiniteTopology_properties`: it is a group topology, the projection to \(\mathrm{GL}_r(K_w)\) is
  a local homeomorphism, and `kpFinitePlaceCoverEquiv` is a homeomorphism onto the local cover with
  the topology of `kpFiniteSplitData` (`induced_mulEquiv_topology`, using
  `kpFinitePlaceCoverEquiv_right`).
- `kpFiniteTopology_isHomeomorph`: at \(w=v\), `kpFinitePlaceCoverEquiv` is a homeomorphism onto
  the local cover with the topology `Dv.topology`.
- `kpFiniteTopology_isOpen_liftedLevel`: at a tame finite place \(w\neq v\) the lifted level
  `liftedLevel (.inl w)` is open: it is the preimage under `kpFinitePlaceCoverEquiv` of the range
  of the lift of `kpFiniteTameSplitData`, which is clopen (`LocalSplitData.isClopen_range_lift`).
