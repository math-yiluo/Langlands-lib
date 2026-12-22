# The tempered L-parameter of a representation of a standard Levi subgroup of `O_{2m+2}`

## Source

- J. Arthur, *The endoscopic classification of representations: orthogonal and
  symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, p. 80 (PDF p. 96). A
  Levi subgroup and its parameter have parallel decompositions
  `M ≅ GL(N'_1) × ⋯ × GL(N'_{r'}) × G_-` and `φ = φ'_1 × ⋯ × φ'_{r'} × φ_-` (2.3.4), each
  general linear factor of `M` embedded diagonally as `g ↦ g × g^∨`. In the standard
  representation of the dual group the weight spaces of a block carry `φ'_k` and its dual. The
  normalizing factor is computed from `φ` (2.3.5).
- The same source, p. 83 (PDF p. 99), Proposition 2.3.1, and its proof on pp. 83–87: `π` is
  tempered with parameter `φ`, the packet of `φ_-` is the one attached by the local
  classification in lower degree, and the normalizing factor `r_{P'|P}(π_λ)` is computed from
  `φ`.
- AGIKMS (arXiv:2410.13504v3), §1.7, p. 25: the normalizing factors of the full orthogonal
  group use the adjoint representation of `ᴸM°`, the L-group of the identity component `M°` of
  the Levi subgroup.

The weight conventions are those of the module
`Langlands.Endoscopy.GenericIntertwining.ClassicalBlockPairs` (see its Markdown, section on
the full orthogonal group): the Levi datum is `Even.fullLevel s ρ`, whose split centre is that
of `M°`. When `M°` has a split factor `SO_2 ≅ GL_1`, its coordinate `e_m` lies in this split
centre (the Markdown of `Langlands.Endoscopy.Classical.TitsLevi`: in type D a single remaining
zero coordinate keeps its cocharacter unless the Galois involution changes its sign), and
`X (e_m)`, `X (-e_m)` are a character `χ` of `W_F` and its inverse.

## Definitions

Let `F` be a p-adic field, `d ∈ Fˣ`, and `ClassicalTits.Even.fullPoints m d` the full
orthogonal group `O_{2m+2}` of the form of discriminant `d` in the coordinates of the matrix
model `points m d` of `SO_{2m+2}`. A standard flag `s` has cuts `c = s.cuts` of `m` and an
optional wing, a square root of `d` in `F`. Its standard Levi subgroup in `O_{2m+2}` is
`ClassicalTits.Even.fullM s`.

- `IsFullBlockLeviProduct F s e : Prop`, for a monoid homomorphism
  `e : s.cuts.Blocks F × fullPoints (m - c.last) d →* fullM s`: for all blocks `a`, all
  `h ∈ EvenOrthogonal.full (m - c.last) d` and all indices `i, j`, the entry
  `(coord m i, coord m j)` of `e (a, FullLevi.chart F (m - c.last) d h)` is the `i`-th
  coordinate of `s.cuts.blockAction a h` applied to the `j`-th basis vector. These entries
  determine `e`. For a flag without wing the Library's `ClassicalTits.Even.FullLevi.stableProduct`
  (module `Langlands.Endoscopy.Classical.EvenFullLevi`) is a continuous isomorphism of this
  form: its field `entry` gives these entries after `h` is replaced by `chart h`.
- `IsFullWingLeviProduct F c r e : Prop`, for a square root `r` of `d` in `F` and
  `e : c.finish.Blocks F →* fullM ⟨c, some r⟩`: the entry `(coord m i, coord m j)` of `e a` is
  that of `c.wingAction r a`. For `c.last < m`, `FullLevi.wingProduct c r` is a continuous
  isomorphism of this form (field `entry`).
- `IsFullBlockInducingModel F s π τ σ : Prop`, for representations `π` of `fullM s`, `τ_k` of
  `GL_{width k}(F)` and `σ` of `fullPoints (m - c.last) d`: there is `e` with
  `IsFullBlockLeviProduct F s e` through which `π` is isomorphic to `(⊠_k τ_k) ⊠ σ`
  (`IsBlockTensorModel`).
- `IsFullWingInducingModel F c r π τ : Prop`: there is `e` with `IsFullWingLeviProduct F c r e`
  through which `π` is isomorphic to `⊠_k τ_k`.
- `IsTemperedFullBlockLeviParameter F s ρ cGL L η ψ e X π τ σ : Prop`, for
  - a flag `s`, a field `K ⊇ F` of characteristic zero and `ρ ∈ K` (the Levi datum
    `Even.fullLevel s ρ`);
  - a map `cGL : Correspondence.FullMap F` and a local packet system
    `L : Classification.LocalSystem (localWeilGroup F)`;
  - `η` and a parameter `ψ` of the index `G_- = evenIndex (m - c.last) η` of
    `SO_{2(m - c.last) + 2}`, whose packet tables are tables of packets of the full orthogonal
    group;
  - a continuous isomorphism `e` from the group of points of the packet table of `G_-` at the
    key of `ψ` onto `fullPoints (m - c.last) d`;
  - `X : Weight (m + 1) → Σ n, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n`,
    the weight spaces of the standard representation of the dual group;
  - representations `π` of `fullM s`, `τ_k` of `GL_{width k}(F)` and `σ` of
    `fullPoints (m - c.last) d`.

  It holds when:
  1. `s` has no wing;
  2. `π` has the block inducing model `(τ_k)_k, σ` (`IsFullBlockInducingModel`);
  3. `η` is the discriminant character of `d` (`IsDiscriminantCharacter`);
  4. for each block `k ∈ c.ends` and each coordinate `i` with `c.start k ≤ i < k`, there
     are `φ, φ'` of dimension `width k` with
     `X (restrict (Even.fullLevel s ρ) (axis i)) = ⟨width k, φ⟩`,
     `X (restrict (Even.fullLevel s ρ) (-axis i)) = ⟨width k, φ'⟩`, `φ` tempered
     (`TemperedL`), `φ'` equivalent to the dual of `φ`, and `τ_k` attached to `φ` by `cGL`
     through `baseWeilEquiv F` (`IsGLParameterOf`);
  5. there is `φ₀ : LRep .nonarchimedean (Tower.base F) (2(m - c.last) + 2)` such that
     - unless `c.last = m` and `d` is a square, `X 0 = ⟨2(m - c.last) + 2, φ₀⟩`;
     - if `c.last = m` and `d` is a square (the residual group is the split `O_2`), the zero
       weight space `X 0` is zero-dimensional, and there are characters `χ, χ'` with
       `X (restrict (Even.fullLevel s ρ) (axis (Fin.last m))) = ⟨1, χ⟩`,
       `X (restrict (Even.fullLevel s ρ) (-axis (Fin.last m))) = ⟨1, χ'⟩`, `χ'` equivalent
       to the dual of `χ`, and `φ₀ ≅ χ ⊕ χ'` (`Parameter.IsBlockSum φ₀ χ χ'`);
     - `φ₀` read on `W_F` (through `CoTempered.ground` and `baseWeilEquiv F`) is the restriction
       of a tempered Arthur representative of `ψ` (`RepresentsTemperedParameter`);
  6. `RepresentsOccurrence` for the table of `G_-` at the key of `ψ`, through `e`: `σ` is
     isomorphic to the model of an occurrence of the packet of `ψ`.

  Unlike `IsTemperedBlockLeviParameter` for `SO_{2m+2}`, there is no exclusion of a square
  discriminant when `c.last = m`: the split `O_2` is not a torus, and the L-parameter of its
  representations is the orthogonal sum `χ ⊕ χ⁻¹` of a character and its inverse. In the other
  cases every
  coordinate `i ≥ c.last` restricts to zero on the split centre, so the residual parameter is
  the zero weight space, as for `SO_{2m+2}`.
- `IsTemperedFullWingLeviParameter F c r ρ cGL X π τ : Prop`, for a square root `r` of `d` in
  `F`, the flag `⟨c, some r⟩` with standard Levi subgroup
  `fullM ⟨c, some r⟩ = ∏_{k ∈ c.finish.ends} GL_{width k}(F)`, `K`, `ρ`, `cGL`, `X` as above, a
  representation `π` of `fullM ⟨c, some r⟩` and representations `τ_k` of `GL_{width k}(F)`. It
  holds when `c.last < m`; `π` has the wing inducing model `(τ_k)_k`
  (`IsFullWingInducingModel`); for each block `k` of `c.finish` and each coordinate `i` of `k`,
  with `ε_i = wingAxis ⟨c, some r⟩ ρ i`, the weight spaces
  `X (restrict (Even.fullLevel ⟨c, some r⟩ ρ) ε_i)` and of `-ε_i` satisfy the conditions of
  item 4; and `X 0` is zero-dimensional.

  The condition `c.last < m` excludes the flags with a wing after the last cut `m`. The Levi
  subgroup of such a flag in `O_{2m+2}` is `fullM` of the flag `eraseWing` without wing
  (`ClassicalTits.Even.stableFlag`), a product of general linear groups and the split `O_2`,
  and its representations are treated by `IsTemperedFullBlockLeviParameter` for that flag.

## Use

These predicates are the full orthogonal counterparts of `IsTemperedBlockLeviParameter` and
`IsTemperedWingLeviParameter` (module
`Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalLeviParameter`). The weight spaces `X`
are those through which `ArthurNormalization.BlockPairs (Even.fullLevel s ρ) X pair` computes
Arthur's normalizing factors for `O_{2m+2}`. The predicates place no condition on `cGL`, `L`
or `K`. A statement using them adds the hypotheses on the GL correspondence and the conditions
on the packet system that it needs.
