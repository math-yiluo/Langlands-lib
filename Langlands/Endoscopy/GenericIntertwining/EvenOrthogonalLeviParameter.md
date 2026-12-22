# The tempered L-parameter of a representation of a standard Levi subgroup of `SO_{2m+2}`

## Source

- J. Arthur, *The endoscopic classification of representations: orthogonal and
  symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, p. 80 (PDF p. 96). A
  Levi subgroup and its parameter have parallel decompositions
  `M ≅ GL(N'_1) × ⋯ × GL(N'_{r'}) × G_-` and `φ = φ'_1 × ⋯ × φ'_{r'} × φ_-` (2.3.4), each
  general linear factor of `M` embedded diagonally as `g ↦ g × g^∨`. In the standard
  representation of the dual group the weight spaces of a block carry `φ'_k` and its dual,
  and the zero weight space carries `φ_-`. The normalizing factor is computed from `φ`
  (2.3.5).
- The same source, §1.5, Theorem 1.5.1 and the following paragraph, p. 42 (PDF p. 58): the
  tempered L-packets `Π̃_φ` are composed of `Õut_N(G)`-orbits of tempered representations.
  For `G = SO_{2n}` these are the orbits under conjugation by the full orthogonal group.
- The same source, §1.2: the quasi-split `SO_{2n}` is attached to a quadratic character
  `η` of `W_F`, the character of the discriminant, and its parameters are orthogonal of
  degree `2n` with determinant `η`.
- The same source, p. 83 (PDF p. 99), Proposition 2.3.1, and its proof on pp. 83–87: `π` is
  tempered with parameter `φ`, the packet of `φ_-` is the one attached by the local
  classification in lower degree, and the normalizing factor `r_{P'|P}(π_λ)` is computed from
  `φ`.

## Definitions

Let `F` be a p-adic field, `d ∈ Fˣ`, and `points m d` the quasi-split `SO_{2m+2}` of
discriminant `d` in the Library's matrix model, with standard flags `s` (cuts `c = s.cuts` of
`m` and an optional wing, a square root of `d` in `F`).

- `IsDiscriminantCharacter F d η : Prop`, for `η : Option (Quadratic (localWeilGroup F))`:
  there is a square root `z` of `d` in `AlgebraicClosure F` such that for every `w ∈ W_F`,
  `η(w) = 1` exactly when the image of `w` in the absolute Galois group
  (`Weil.Local.localProjection F`) fixes `z`. An absent `η` is read as the trivial character.
  So `η` is absent exactly when `d` is a square, and otherwise `η` is the quadratic character
  of `F(√d)/F`. The condition determines `η`, since the characters in `Quadratic` are
  nontrivial.
- `evenIndex k η : Classification.Index Q` is `Index.evenO (k + 1) η`, the index of the
  packet systems for `SO_{2k+2}` with discriminant character `η`, of standard degree
  `2k + 2`. The packet tables of the even orthogonal indices are tables of packets of the
  full orthogonal group, whose identity subgroup is `SO`.
- `IsTemperedBlockLeviParameter F s ρ cGL L η ψ e X π τ σ : Prop`, for
  - a flag `s`, a field `K ⊇ F` of characteristic zero and `ρ ∈ K` (the Levi datum
    `Even.level s ρ` of the frame `Even.frame m d ρ hρ`; for a flag without wing it does not
    depend on `ρ`);
  - a map `cGL : Correspondence.FullMap F` and a local packet system
    `L : Classification.LocalSystem (localWeilGroup F)`;
  - `η` and a parameter `ψ` of the index `G_- = evenIndex (m - c.last) η` of
    `SO_{2(m - c.last) + 2}`;
  - a continuous isomorphism `e` from the identity subgroup of the group of the packet table
    of `G_-` at the key of `ψ` onto `points (m - c.last) d`;
  - `X : Weight (m + 1) → Σ n, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n`,
    the weight spaces of the standard representation of the dual group;
  - a representation `π` of the standard Levi subgroup `M` of `s`, representations `τ_k` of
    `GL_{width k}(F)` and `σ` of `points (m - c.last) d`.

  It holds when:
  1. `s` has no wing, and `d` is not a square if `c.last = m`. When `d` is a square and
     `c.last = m`, the middle group `SO_2` is a split torus. Then the parameter of `π` is
     carried by the weights `± e_m`, and this Levi subgroup is also the Levi subgroup of a
     flag with wing, treated by `IsTemperedWingLeviParameter`;
  2. `π` has the block inducing model `(τ_k)_k, σ` (`IsBlockInducingModel`);
  3. `η` is the discriminant character of `d`;
  4. for each block `k ∈ c.ends` and each coordinate `i` with `c.start k ≤ i < k`, there
     are `φ, φ'` of dimension `width k` with
     `X (restrict (Even.level s ρ) (axis i)) = ⟨width k, φ⟩`,
     `X (restrict (Even.level s ρ) (-axis i)) = ⟨width k, φ'⟩`, `φ` tempered
     (`TemperedL`), `φ'` equivalent to the dual of `φ`, and `τ_k` attached to `φ` by `cGL`
     through `baseWeilEquiv F : localWeilGroup F ≃ Tower.base F` (`IsGLParameterOf`);
  5. `X 0 = ⟨2(m - c.last) + 2, φ₀⟩`, and `φ₀` read on `W_F` (through
     `CoTempered.ground` and `baseWeilEquiv F`) is the restriction of a tempered Arthur
     representative of `ψ` (`RepresentsTemperedParameter`);
  6. `RepresentsIdentityOccurrence` for the table of `G_-` at the key of `ψ`, through `e`:
     `σ` maps nonzero and equivariantly into the restriction to `SO` of the model of an
     occurrence of the packet of `ψ`. This is Arthur's convention for even orthogonal
     groups: `σ` lies in the packet up to conjugation by the full orthogonal group.
- `wingAxis s ρ i : ClassicalTits.Lattice (m + 1)` is `-e_m` when `i = m` and the wing of `s`
  is the opposite root `-ρ` (`Even.Turned s ρ`), and `e_i` otherwise. These are the signed
  coordinates on which the level of `Even.level s ρ` is minus the cut label, as for the
  coordinates `e_i` of a flag without wing.
- `IsTemperedWingLeviParameter F c r ρ cGL X π τ : Prop`, for a square root `r` of `d` in
  `F`, the flag `⟨c, some r⟩` with standard Levi subgroup
  `M = ∏_{k ∈ c.finish.ends} GL_{width k}(F)` (the last block, of the coordinates
  `c.last ≤ i ≤ m`, embedded through the wing `r`), `K`, `ρ`, `cGL`, `X` as above, a
  representation `π` of `M` and representations `τ_k` of `GL_{width k}(F)`. It holds when
  `π` has the wing inducing model `(τ_k)_k` (`IsWingInducingModel`); for each block `k` of
  `c.finish` and each coordinate `i` of `k`, with `ε_i = wingAxis ⟨c, some r⟩ ρ i`, the
  weight spaces `X ε_i` and `X (-ε_i)` satisfy the conditions of item 4; and `X 0` is
  zero-dimensional.

## Use

These predicates are the even orthogonal counterparts of
`SplitBC.IsTemperedLeviParameter` (module
`Langlands.Endoscopy.GenericIntertwining.ClassicalLeviParameter`). The weight spaces `X` are
those through which `ArthurNormalization.BlockPairs (Even.level s ρ) X pair` computes Arthur's
normalizing factors with `frameWeightData (Even.frame m d ρ hρ) (Even.level s ρ)`. The
predicates place no condition on `cGL`, `L` or `K`. A statement using them adds the
hypotheses on the GL correspondence and the conditions on the packet system that it needs.
