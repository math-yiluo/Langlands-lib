# Occurrences in the tempered packets of a local packet system

## Source

- J. Arthur, *The endoscopic classification of representations: orthogonal and
  symplectic groups*, AMS Colloquium Publications 61 (2013), §1.5, Theorem 1.5.1, p. 42
  (PDF p. 58). Part (b): for a bounded parameter `φ`, the packet `Π̃_φ` consists of
  tempered representations, is multiplicity free, and maps bijectively onto the
  characters of `S_φ` when `F` is nonarchimedean; every tempered representation lies in
  exactly one packet. The members of `Π̃_φ` are `Õut_N(G)`-orbits of representations.
- J. Arthur, *op. cit.*, §2.3, pp. 83–86 (PDF pp. 99–102). The proof of Proposition 2.3.1
  writes a tempered representation of a standard Levi subgroup `M ≅ ∏ GL_{n_i} × G_-` as
  `π_1 ⊗ ⋯ ⊗ π_k ⊗ σ`. It takes `σ` in the packet of a tempered parameter `φ_-` of `G_-`
  and uses Theorem 1.5.1 for `G_-`, a group of smaller degree.

## Definitions

All four are `Prop`-valued and contain no proof.

- `RepresentsOccurrence B x e σ`. Here `B : PacketTable K` is a packet table (module
  `Langlands.Endoscopy.Classification.LocalPackets`), `x : Key K` a key,
  `e : (B.group x).X ≃ₜ* H` a continuous group isomorphism onto a topological group `H`,
  and `σ : Representation ℂ H V`. The predicate says that some occurrence
  `j : (B.packet x).Occ` has `σ ∘ e` isomorphic (`Representation.Equiv`) to the
  representation of the model `(B.group x).model ((B.packet x).label j)` of its label. So
  `σ` is a member of the packet of `x`, transported to `H`.
- `RepresentsIdentityOccurrence B x e σ`, with `e` a continuous isomorphism from the
  identity subgroup `(B.group x).identity` onto `H`. The predicate says that some
  occurrence `j` has a nonzero intertwining map (`Representation.IntertwiningMap`) from
  `σ ∘ e` into the restriction of the model of `(B.packet x).label j` to the identity
  subgroup.
- `RepresentsTemperedParameter G c φ`. Here `G : Index (Quadratic W)`, `c : G.Param` and
  `φ : LRep .nonarchimedean G.Weil G.degree` an L-parameter (module
  `Langlands.Endoscopy.Parameter.LocalGL`). The predicate says that some representative
  `ψ : ARep .nonarchimedean G.Weil G.degree` has class `c`, satisfies `TemperedA ψ` (it is
  trivial on the Arthur `SL₂`) and restricts to `φ` at Arthur coordinate one
  (`restrictHom ψ.val = φ.val`). In words, `c` is the bounded parameter class of `φ`
  viewed as an A-parameter.
- `TemperedPacketsBelow L N`, for a local system `L : LocalSystem W` (module
  `Langlands.Endoscopy.Classification.LocalSystem`) and `N : ℕ`. For every index `H` with
  `H.degree < N` and every tempered `φ : H.Param`, it requires `L.Character H φ` (the
  pairing and the endoscopic character relations) and
  `(L.table H.extension).TemperedSubset (H.key φ)`. The latter says the packet consists of
  tempered classes and its occurrences map bijectively onto its support, with a labeling
  of the support by characters (`AddChar`) of the component quotient
  `(B.P x).family.Full` that agrees with the pairing.

## Notes

- `TemperedPacketsBelow L N` is the restriction of `LocalSystem.TemperedInput` to degrees
  strictly below `N`; `TemperedInput G` takes all degrees `≤ G.degree`. This is the form
  of Theorem 1.5.1 that Arthur's induction allows in the proof of Proposition 2.3.1. There
  the residual group `G_-` of a proper Levi subgroup has smaller degree than `G`.
- The two occurrence predicates correspond to the two readings of a packet member. In a
  packet table, `Points.connected` forces the identity subgroup to be the whole group of
  points except at even orthogonal indices, where the group of points may be the full
  orthogonal group `O_{2n}(F)`. For a matrix model of the full orthogonal group, use
  `RepresentsOccurrence` through an isomorphism of the full groups. For an irreducible
  `σ` of a special orthogonal group `SO_{2n}(F)`, `RepresentsIdentityOccurrence` says that
  `σ` occurs in the restriction to `SO_{2n}(F)` of an `O_{2n}(F)`-member. That restriction
  is the sum of the `O_{2n}(F)`-orbit of `σ`, which is Arthur's reading of a member of
  `Π̃_φ` as an `Õut_N(G)`-orbit. When the identity subgroup is the whole group and `σ` and
  the member are irreducible, the two predicates agree: a nonzero intertwining map between
  irreducible representations is bijective.
- The isomorphisms `e` are bare continuous group isomorphisms. Membership of a packet is
  a property of isomorphism classes of representations, so no compatibility with Haar
  measures is needed for these predicates.
- For unitary indices, `G.Weil` is the kernel of the quadratic character, the Weil group
  of the quadratic extension, and `RepresentsTemperedParameter` compares parameters over
  that group.
