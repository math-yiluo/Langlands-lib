# Flag stabilizers and Levi products of split `Sp_{2n}` and `SO_{2n+1}`: proof

The module `Langlands.Endoscopy.Classical.SplitBCLeviProof` proves
`Langlands.Endoscopy.SplitBC.LeviHypothesesStatement` of
`Langlands.Endoscopy.Classical.SplitBCLeviStatement`, as the theorem
`Langlands.Endoscopy.SplitBC.leviHypothesesStatement`, the conjunction of

- `flagStabilizerStatement : FlagStabilizerStatement`: an element `g` of
  `SplitBC.points b n F` lies in the parabolic `P` of `standardParabolic F c` exactly when
  `g` maps each totally isotropic subspace `flag b n F k`, `k ∈ c.ends`, onto itself;
- `leviStatement : LeviStatement`: the Levi subgroup `M` of `standardParabolic F c` is
  isomorphic as a topological group to `∏_{k ∈ c.ends} GL_{width k}(F) × G_{n - c.last}(F)`,
  with the block of `k` in the coordinates `c.start k + i` and the smaller group in the
  coordinates `c.last + x`.

These are the standard descriptions of the standard parabolics `P = MN` of the classical
groups used by Atobe, Gan, Ichino, Kaletha, Mínguez and Shin (arXiv:2410.13504v3, Appendix
A.3 for the matrix realization, §1.10 and §5 for the Levi subgroups
`GL_{k_1} × ⋯ × GL_{k_t} × G_0`, §6.4 for the parabolic as the stabilizer of a totally
isotropic subspace). The proof below works directly with the matrix model of the Library.

All auxiliary declarations live in the namespace `Langlands.Endoscopy.SplitBC.LeviBlocks`.

## Labels and Levi coordinates

The parabolic `P` and the Levi `M` of `standardParabolic F c` are the parabolic and Levi
subgroups of the block shape `shape (cutLabel b c)` intersected with the points: a matrix lies
in the parabolic when its `(x, y)` entry vanishes whenever `cutLabel b c y < cutLabel b c x`,
and in the Levi when it vanishes whenever the labels differ.

- `key c k` is the (negative) label of the block ending at the cut `k`; `key_neg`,
  `key_strictMono` and `key_injective` record its properties, and `cutLabel_blockPos`,
  `cutLabel_rev_blockPos`, `cutLabel_middlePos` compute the labels of the block coordinates,
  of their reflections `x ↦ x.rev` and of the anisotropic middle.
- `Cell c = Σ k : c.ends, Fin (c.width k)` indexes the coordinates of the general linear
  blocks, and `Coord b c = Cell c ⊕ (Index b (n - c.last) ⊕ Cell c)` indexes all coordinates
  as blocks, middle and reflected blocks. `cellPos` sends them to `Index b n`;
  `cellPos_injective` and `cellPos_surjective` give the equivalence `cellEquiv`, and
  `cellPos_swap` shows that `cellSwap` (exchanging the two copies of `Cell c`) is the
  reflection `x ↦ x.rev`. `cutLabel_cellPos` computes all labels through `coordLabel`.

## The Levi embedding

- `cellMatrix c a` is the block diagonal matrix `blockDiagonal' a` of a family of blocks
  `a : c.Blocks F` in the cell coordinates.
- `coordMatrix b c a h = fromBlocks (cellMatrix c a) 0 0 (fromBlocks h 0 0 (cellMatrix c a⁻¹)ᵀ)`
  is the Levi matrix in the Levi coordinates; `coordMatrix_mul` and `coordMatrix_one` make it a
  monoid homomorphism `coordHom`, and `leviHom b c F` is its reindexing along `cellEquiv`,
  a monoid homomorphism `c.Blocks F × GL_{size b (n - c.last)}(F) →* GL_{size b n}(F)`.
- `leviHom_blockPos` and `leviHom_middlePos` read off the entries required by
  `LeviStatement`; `leviHom_injective` follows from them, `det_leviHom` shows that the
  determinant of `leviHom (a, h)` is that of `h`, and `leviHom_mem_leviSubgroup` that
  `leviHom (a, h)` is block diagonal for the labels (`coordMatrix_eq_zero`).

## Membership in the group

The points are the fixed points of the twisted involution `SelfDualBlocks.twist (gramUnit b n F)`
(with the determinant condition for `SO_{2n+1}`), via `mem_points_iff` of
`Langlands.Endoscopy.Classical.SplitBCParabolic`.

- `twist_gramUnit_apply` computes the entries of the twisted involution: the `(x, y)` entry of
  the twist of `g` is `(gramSign x.rev)⁻¹ · (g⁻¹)_{y.rev, x.rev} · gramSign y.rev`.
- `twist_leviHom` shows that the twist of `leviHom (a, h)` is `leviHom (a, twist h)`: on the
  blocks, the signs of `x.rev` and `y.rev` agree (`gramSign_blockPos`,
  `gramSign_rev_blockPos`), so the twist exchanges the block `a` and the inverse transposed
  block, and on the middle the signs are those of the smaller form (`gramSign_middlePos`).
- `leviHom_mem_points_iff`: by `twist_leviHom`, injectivity of `leviHom` and `det_leviHom`,
  `leviHom (a, h)` lies in `points b n F` exactly when `h` lies in `points b (n - c.last) F`.

## The blocks of a Levi element

- `blockMat` and `midMat` extract the diagonal blocks of a matrix; `blockMat_mul` and
  `midMat_mul` show that they are multiplicative on block diagonal matrices (the sum over all
  coordinates reduces to the block by `Fintype.sum_of_injective`).
- `blockUnits` takes the blocks of an invertible `g` that is block diagonal together with
  `g⁻¹`; `blockUnits_leviHom` shows `blockUnits (leviHom (a, h)) = (a, h)`, and
  `leviHom_blockUnits` shows `leviHom (blockUnits g) = g` for `g` in the points: the entries
  with different labels vanish, those of the blocks and the middle are the extracted ones, and
  those of the reflected blocks are determined by the fixed-point equation through
  `twist_gramUnit_apply`.
- `leviM b c F` is the Levi subgroup inside the points; `leviBlocks` and `leviMap` are inverse
  to each other (`leviBlocks_snd_mem` uses `leviHom_mem_points_iff`).
- `leviEquiv : (c.Blocks F × points b (n - c.last) F) ≃ₜ* leviM b c F` is the resulting
  isomorphism. Continuity of `leviHom` (`continuous_leviHom`) follows from continuity of
  `blockDiagonal'`, `fromBlocks`, transposition and reindexing, together with continuity of
  inversion; continuity of the inverse follows from continuity of `Matrix.submatrix`.
  `leviStatement` is `leviEquiv` with the entry formulas `leviHom_blockPos` and
  `leviHom_middlePos`.

## The flag stabilizer

- `mem_flag_iff`: a vector lies in `flag b n F k` exactly when its coordinates `i ≥ k`
  vanish.
- `flag_map_eq_iff` reduces `g(flag k) = flag k` to `g(flag k) ≤ flag k` and
  `g⁻¹(flag k) ≤ flag k`, and `flag_map_le_iff` turns the inclusion into the vanishing of the
  entries `(i, j)` with `k ≤ i` and `j < k`.
- `cutLabel_lt_of_end`: if `k ∈ c.ends`, `k ≤ i` and `j < k`, then the label of `j` is
  smaller than that of `i`; so an element of `P` (and its inverse) stabilizes every flag.
- Conversely (`flagStabilizer_iff`), suppose `g` stabilizes the flags and the label of `y` is
  smaller than that of `x`. If `y < c.last`, then `y` lies in the block of some cut `k` and
  `x ≥ k` (`le_of_cutLabel_lt`), so `g_{x, y} = 0` by `apply_eq_zero_of_flags`. Otherwise the
  label of `y` is nonnegative, the labels are self-dual (`cutLabel_isSelfDual` of
  `Langlands.Endoscopy.Classical.SplitBCParabolic`), and the
  entry `g_{x, y}` equals, up to signs, the entry `(g⁻¹)_{y.rev, x.rev}` by
  `twist_gramUnit_apply` and the fixed-point equation; this entry vanishes by the first case
  applied to `g⁻¹`, since `x.rev < c.last`.

`flagStabilizerStatement` is `flagStabilizer_iff`, and `leviHypothesesStatement` is the pair
`⟨flagStabilizerStatement, leviStatement⟩`. The module uses no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`.
