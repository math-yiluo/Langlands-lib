# Integral outside levels for ordinary central data

`Langlands.Stabilization.Ordinary.RealizedLevels.levels` proves
[`LevelsStatement`](RealizedLevels.md). Let \(G\) be a global K-group over a
number field \(F\), with central torus \(Z\), character \(\zeta\) and transfer
levels `Lv`. Suppose the finite set \(E\) contains all infinite places and
`Lv` is integral and `Lv.tests ζ` is good at every place outside \(E\).
For each component \(i\), each central datum \(A\) satisfying
`Matches Z ζ i A` and each finite \(V \supseteq E\), there is an `A.Level`
whose set of places is \(V\) and whose subgroup satisfies `OutsideFits`.
The proof derives this from the restricted product and the compatibility of
central embeddings with localization.

## The compact open subgroup

In the coefficient groups of the component, `G.integralLevels i` gives the
integral subgroups \(U_p\) at finite places. Take `integralAway G i V` to be
the subgroup of the away group cut out by \(x_p\in U_p\) at **every** finite
place. For \(p\) in \(V\), this is automatic since \(x_p=1\). Outside \(V\),
`GlobalKGroup.mem_integralLevels` and
`ComponentLocalization.fromPlacePoints_atPlace` express this condition in the
chosen local component. By `Lv.IntegralOutside E`, its subgroup there is the
transfer level. This proves `integralAway_iff`, the criterion in `OutsideFits`.

The two directions of the product identification enter separately.

* For openness, each \(U_p\) is the inverse image of the open integral subgroup
  under the continuous `fromPlacePoints`. Every adelic point belongs to these
  subgroups almost everywhere by `GlobalKGroup.eventually_mem_integralLevels`.
  Thus `isOpen_finiteIntegralSubgroup` gives an open subgroup of the adelic
  group, which we pull back to the away group.
* For compactness, fix a regular function. Choose a point of \(U_p\) at which
  its value is nonintegral whenever possible, and the identity otherwise.
  Put the identity at infinity. `GlobalKGroup.restricted_integralLevels`
  realizes this family by an adelic point. The value of the regular function
  at this point is integral almost everywhere, so only finitely many places
  admit any nonintegral value on \(U_p\). This is `uniform_integralLevels`.
  Each \(U_p\) is compact as the continuous image under `toPlacePoints` of the
  corresponding compact subgroup. With \(\{1\}\) at infinity,
  `isCompact_setOf_forall_atPlace_mem` now gives a compact set of adelic
  points. Its preimage under the closed inclusion of the away group is
  compact and equals `integralAway G i V` because \(V\) contains infinity.

## The character and splitting

By `Matches.image`, an away central point in this subgroup is the image of
some \(z\in Z(\mathbb A_F)\). At a place of \(V\), its coordinate is the
identity. The central embedding is a closed immersion, hence injective on
completion points, so \(z_v=1\) there. At each remaining place \(p\), lift
\(z_p\) to the local model by `GlobalCentralTorus.toPlacePoints_surjective`.
The first identity of `centralHeight` and `atPlace_map` identify its local
image with the given component coordinate, which belongs to the transfer
level. Thus `PlaceTests.Good.unramified` makes the local character one.

By `GlobalCentralTorus.Character.character_truncate` the character on every
finite truncation of \(z\) is a product of these ones. The truncations tend
to \(z\) by `AdelicGroupPoints.tendsto_truncate`. Continuity gives
\(\zeta(z)=1\), which `Matches.character` transfers to the character of \(A\).
Finally `ofPlaces_atPlaces_mem_map` applied to the torus embedding preserves
its adelic image when retaining just the coordinates of \(V\). Rewriting
with `Matches.image` gives the required splitting of \(A.Z\).
