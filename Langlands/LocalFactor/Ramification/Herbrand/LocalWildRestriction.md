# Restrictions of wild inertia and of high upper ramification groups

The module `Langlands.LocalFactor.Ramification.Herbrand.LocalWildRestriction` proves four
theorems in the namespace `Langlands.Ramification.Local`. They concern a nonarchimedean local
field `K` (of either characteristic) with residue field `𝓀[K]`, and, for the last three, a
specified separable closure `Ω` of `K`. The groups are the Library's:

- `localWildInertia K Ω`, wild inertia: the Krull closure of the union of the absolute upper
  ramification groups `G^v`, `v > 0`;
- `localAbsoluteUpperRamificationGroup K Ω u`, the group `G^u`;
- `lowerRamificationGroup (localTopologicalData K L) K i`, the lower ramification group `G_i`
  of a finite extension `L/K`;
- `absoluteFiniteRestriction K Ω L`, the restriction `Ω ≃ₐ[K] Ω → Gal(L/K)` to a finite
  Galois subextension `L`.

## The theorems

- `isPGroup_localLowerRamificationGroup_one`: for a finite extension `L/K`, the first lower
  ramification group of `L/K` is a `p`-group, where `p = ringChar 𝓀[K]`.
- `exists_pow_eq_one_of_mem_localWildInertia`: if `σ ∈ localWildInertia K Ω` and `L` is a
  finite Galois subextension, then the restriction of `σ` to `L` raised to the power `p ^ a`
  is `1` for some `a`.
- `localAbsoluteUpperRamificationGroup_le_localWildInertia`: for `u > 0`, the group `G^u` is
  contained in wild inertia.
- `exists_pos_forall_absoluteFiniteRestriction_eq_one`: for every finite Galois subextension
  `L` there is `u > 0` such that every element of `G^u` restricts to `1` on `L`.

## Proofs

**`isPGroup_localLowerRamificationGroup_one`.** Write `T = localTopologicalData K L` and
install its topology, valuative relation, valuative extension and local-field structure on
`L`. The integer ring `T.Integers` carries the action `integerAction T K`, and the lower
groups are the Library's `Ramification.lowerGroup` for that action. The residue
characteristics of `K` and `L` agree (`Algebra.ringChar_eq`, with the residue-field algebra
supplied through `Langlands.GaloisCohomology.Local.valuation_hasExtension`). So the image of
`p` in `T.Integers` has residue `0`, that is, it lies in the maximal ideal. The lower
filtration terminates (`exists_lowerRamificationGroup_eq_bot`). Hence
`Ramification.isPGroup_lowerGroup_one_of_terminates` applies: the `p ^ k`-th power of an
element of `G_1` lies in `G_(k+1)`, which is trivial for `k` large.

**`exists_pow_eq_one_of_mem_localWildInertia`.** By `absoluteUpperWildInertia`, wild inertia
is the intersection over all finite Galois subextensions `L` of the preimages of the first
lower groups of `L/K`. So the restriction of `σ` to `L` lies in that first lower group, which
is a `p`-group by the previous theorem.

**`localAbsoluteUpperRamificationGroup_le_localWildInertia`.** Wild inertia is by definition
the closure of the supremum of the `G^v` with `v > 0`. So `G^u` lies in the supremum
(`le_iSup₂`), and the supremum lies in its closure (`Subgroup.le_topologicalClosure`).

**`exists_pos_forall_absoluteFiniteRestriction_eq_one`.** The finite upper filtration of
`L/K` is eventually trivial: `exists_upperRamificationGroup_eq_bot` gives `b` with
`Gal(L/K)^v = ⊥` for `v ≥ b`. Take `u = max b 1 > 0`. By
`Wintenberger.localAbsoluteUpperFiniteImage`, the image of `G^u` in `Gal(L/K)` is
`Gal(L/K)^u`, which is trivial.

## Sources

The first theorem is Serre, *Local Fields*, IV §2, Corollary 3 to Proposition 7, p. 67:
`G_1` is a `p`-group. Its proof there, like the Lean proof, uses that `G_i = {1}` for `i`
large (IV §1, Proposition 1, p. 62). The last theorem combines Proposition 14 of IV §3,
p. 74 (upper numbering passes to quotients), with `G^v = {1}` for `v` large in a finite
Galois group (IV §3, p. 74). The description of wild inertia through the first lower groups is that
of `absoluteUpperWildInertia` in `Langlands.LocalFactor.Ramification.Herbrand.LocalAbsoluteImageProof`.

- J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, GTM 67, Springer (1979),
  `serre-1979-local-fields`, IV §1, Proposition 1, p. 62, IV §2, Proposition 7 and
  Corollary 3, p. 67, and IV §3, Proposition 14, p. 74. Retained PDF SHA-256
  `109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`.
