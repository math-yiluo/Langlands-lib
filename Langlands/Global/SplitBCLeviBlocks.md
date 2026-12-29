# The standard Levi subgroups of split `Sp_{2n}` and `SO_{2n+1}` as products

Module `Langlands.Global.SplitBCLeviBlocks`, namespace `Langlands.Global.ClassicalMatrixModel`.

## Mathematical content

Let `G = splitBC K b n` be the split group `Sp_{2n}` (`b = .sp`) or `SO_{2n+1}` (`b = .oddSO`)
over a number field `K`, in the matrix model of the module `Langlands.Global.ClassicalMatrixModel`, and
let `c : EvenOrthogonal.Cuts n` be cuts of `n` with widths `n_1, …, n_r` and `c.last =
n_1 + ⋯ + n_r`. The standard Levi subgroup `M = standardLevi K b n c` of the standard parabolic
of `c` is isomorphic to

`GL_{n_1} × ⋯ × GL_{n_r} × G_-`,  `G_- = splitBC K b (n - c.last)`,

the decomposition used for the global Levi `M' ≅ GL_{n_1} × ⋯ × GL_{n_r} × G'_-` in the proof of
Proposition 2.3.1 of Arthur, *The endoscopic classification of representations: orthogonal and
symplectic groups* (§2.3, p. 84, immediately after Lemma 2.3.3). The paired GL embedding
appears in (2.3.4) on p. 80 and the local representation in (2.3.11) on p. 83.
The isomorphism sends a family `a = (a_k)` of invertible blocks
and a point `h` of `G_-` to the block diagonal matrix

`diag(a_1, …, a_r, h, (a_r⁻¹)ᵀ, …, (a_1⁻¹)ᵀ)`

written in the coordinates of the Library's local Levi decomposition: the Library module
`Langlands.Endoscopy.Classical.SplitBCLeviProof` orders the coordinates of `SplitBC.Index b n` as
`Coord b c = Cell c ⊕ (SplitBC.Index b (n - c.last) ⊕ Cell c)` (the block cells, the coordinates
of the smaller group and the dual cells) through the bijection `cellEquiv c`, and defines the
local embedding `SplitBC.LeviBlocks.leviHom b c F` over a field `F`. This module carries the
same matrix over any commutative ring, in particular over the adele ring `𝔸_K` of a number field
`K`, and shows that it lands in the adelic points of `M`. This gives the forward
homomorphism. Bijectivity and the scheme isomorphism are outside this construction.
The auxiliary comparison over arbitrary fields concerns the bilinear isometry
equations and the determinant cut. The odd special orthogonal interpretation uses
characteristic different from two, including all number-field completions above 2.

## Definitions

Over a commutative ring `R`:

- `LeviBlockFamily c R` (abbrev): `∀ k : c.ends, GL (Fin (c.width k)) R`, one invertible block
  of size `c.width k` for every cut `k`.
- `leviCellMatrix c a`: the block diagonal matrix `Matrix.blockDiagonal'` of the blocks, indexed by
  the cells `Cell c`.
- `leviCoordMatrix b c a h`: the matrix on `Coord b c` with diagonal blocks
  `leviCellMatrix c a`, `h` and `(leviCellMatrix c a⁻¹)ᵀ`, all other entries zero.
- `leviCoordHom b c R`: `(a, h) ↦ leviCoordMatrix b c a h` as a monoid homomorphism to matrices.
- `leviBlockHom b c R : LeviBlockFamily c R × GL (SplitBC.Index b (n - c.last)) R →*
  GL (SplitBC.Index b n) R`: the units of `leviCoordHom` moved to the coordinates
  `SplitBC.Index b n` by `Matrix.reindexAlgEquiv` along `cellEquiv c`.

Over a number field `K`, with `𝔸_K = AdeleRing (𝓞 K) K`:

- `infiniteEval K w : 𝔸_K →+* w.Completion` and `finiteEval K v : 𝔸_K →+* v.adicCompletion K`:
  the components of an adele at an archimedean place `w` and at a finite place `v`, from the
  Library's coordinate projections `adeleProjection K` (module
  `Langlands.Global.AdelicGroupLocalPoints`).
- `leviFamilyHom K b c`: `leviBlockHom` over `𝔸_K` as a homomorphism from
  `LeviBlockFamily c 𝔸_K` times the isometry subgroup
  `FormIsometry.subgroup (SplitBC.gram b (n - c.last) K) (b = .oddSO) 𝔸_K` of `G_-` to the Levi
  family `FormIsometry.leviFamily (SplitBC.gram b n K) (b = .oddSO) (cutWeight b n c)` over
  `𝔸_K`, i.e. to the isometries of `G` in the block parabolic and the block Levi subgroup of the
  standard weights `cutWeight b n c`.
- `adelicLeviHom K b c`:

  `(∀ k : c.ends, AdelicGroupPoints K
  (GeneralLinear.groupScheme (Fin (c.width k)) (CommRingCat.of K))) ×
  AdelicGroupPoints K (splitBC K b (n - c.last)) →* AdelicGroupPoints K (standardLevi K b n c)`,

  the homomorphism `(∏_k GL_{n_k}(𝔸_K)) × G_-(𝔸_K) → M(𝔸_K)` given by `leviFamilyHom K b c` on adelic
  points through the Library's point comparisons `GeneralLinear.affinePointsEquiv`,
  `FormIsometry.affinePointsEquiv` and `FormIsometry.leviPointsEquiv`.

## Results

- `leviCellMatrix_mul`, `leviCellMatrix_one`, `leviCoordMatrix_mul`, `leviCoordMatrix_one`: the
  block matrices are multiplicative.
- `coe_leviBlockHom`, `leviBlockHom_apply`: the matrix of `leviBlockHom b c R (a, h)` is the
  reindexed `leviCoordMatrix b c a h`; its entry at `(cellPos c x, cellPos c y)` is the
  `(x, y)` entry of `leviCoordMatrix b c a h`.
- `leviBlockHom_eq_leviHom`: over a field `L`, `leviBlockHom b c L` is the Library's
  `SplitBC.LeviBlocks.leviHom b c L` (by definition).
- `map_leviBlockHom`: `leviBlockHom` commutes with ring homomorphisms `f : R →+* S` applied to
  every block and to `h`.
- `leviBlockHom_apply_eq_zero`: the entries of `leviBlockHom b c R (a, h)` at coordinates `x, y`
  with different cut labels `SplitBC.cutLabel b c` vanish. Since `cutWeight b n c` is minus the
  cut label, this places the matrix in the block Levi subgroup of the standard weights.
- `map_mem_points_of_mem_subgroup`: a point of `splitBC K b n` over a `K`-algebra `A` is sent by
  any ring homomorphism `A →+* L` to a field `L` into the matrix model `SplitBC.points b n L`.
- `adele_ext`: adeles with the same components at every place are equal.
- `mem_subgroup_of_forall_places`: an invertible matrix over `𝔸_K` whose components at all
  places lie in the matrix models `SplitBC.points b n` over the completions is a point of
  `splitBC K b n` over `𝔸_K`.
- `leviBlockHom_mem_subgroup`: for `h` a point of `G_-` over `𝔸_K` and any family of blocks
  `a`, `leviBlockHom b c 𝔸_K (a, h)` is a point of `G` over `𝔸_K`.

## Proofs

`leviCoordMatrix_mul` multiplies the block matrices with `Matrix.fromBlocks_multiply` and
`Matrix.blockDiagonal'_mul`; `(a a')⁻¹ = a'⁻¹ a⁻¹` turns into the product of the transposed
blocks in the right order. `map_leviBlockHom` and `leviBlockHom_apply_eq_zero` compare entries
coordinate by coordinate: both coordinates are written as `cellPos c x`, `cellPos c y` through
the surjectivity of `cellEquiv c`, and the nine cases of `Coord b c × Coord b c` are evaluated
with `Matrix.fromBlocks_apply` and `Matrix.blockDiagonal'_apply`; the Library lemma
`cutLabel_cellPos` gives the cut labels of the coordinates.

`leviBlockHom_mem_subgroup` is checked place by place. The isometry conditions
`gᵀ J g = J` (and `det g = 1` for `SO_{2n+1}`) are equalities of adeles, hence hold when they
hold at every place (`adele_ext`, `mem_subgroup_of_forall_places`). At a place, the component
of `leviBlockHom b c 𝔸_K (a, h)` is `leviBlockHom` of the components (`map_leviBlockHom`), which
over the completion is the Library's `leviHom` (`leviBlockHom_eq_leviHom`); the Library's
`SplitBC.LeviBlocks.leviHom_mem_points_iff` reduces its membership in the matrix model to that
of the component of `h`, which holds by `map_mem_points_of_mem_subgroup`. The parabolic and Levi
conditions of `leviFamilyHom` follow from `leviBlockHom_apply_eq_zero`, because entries with
equal cut labels have equal standard weights.
