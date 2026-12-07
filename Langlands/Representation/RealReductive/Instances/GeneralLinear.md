# `GL_n(ℝ)` and `GL_n(ℂ)` as linear real reductive groups

Module `Langlands.Representation.RealReductive.Instances.GeneralLinear`, namespace
`Langlands.RealReductive`. The module defines two instances of the structure
`RealReductiveGroup 𝔸 G` of `Langlands.Representation.RealReductive.Basic` on the
Library's general linear groups:

- `glReal n : RealReductiveGroup (Matrix (Fin n) (Fin n) ℝ) (Langlands.GeneralLinear n ℝ)`,
  with `†` the transpose;
- `glComplex n : RealReductiveGroup (Matrix (Fin n) (Fin n) ℂ) (Langlands.GeneralLinear n ℂ)`,
  with `M_n(ℂ)` a real algebra and `†` the conjugate transpose.

To make these instances possible it supplies the module topology instances for real and
complex matrices over `ℝ`, and it proves that the transpose and the conjugate transpose are
positive involutions. It also proves lemmas computing `dagger`, `toUnits`, `equations`,
`hull` and the Cartan involution `cartan` of both instances. It does not identify the
fixed subgroup `K` (`O(n)`, resp. `U(n)`), the subgroup `⁰G` or the Lie algebra of either
instance.

## Source

Wallach, *Real Reductive Groups I* (1988), §2.1.1 and Examples 2.1.2, printed p. 42:

- Example 2.1.2 (1): "`GL(n, ℝ)` is clearly a real reductive group." Read in the data of
  §2.1.1: there are no equations, `G_ℂ = GL(n, ℂ)`, `G_ℝ = GL(n, ℝ)` and
  `G = G₀ = G_ℝ` with the trivial covering; `g* = gᵀ` for real `g`, and the Cartan
  involution is `θ(g) = (g⁻¹)ᵀ`.
- Example 2.1.2 (3): `GL(n, ℂ)` with `ℂⁿ` viewed as `ℝ²ⁿ` and multiplication by `i`
  denoted `J`. Then `GL(n, ℂ)` is the subgroup of `GL(2n, ℝ)` given by the equations
  `gJ - Jg = 0`, and the identification of `ℂⁿ` with `ℝ²ⁿ` can be chosen so that
  `J* = -J`; the conditions of the definition are then satisfied.

## Module topology on matrix algebras

The structure `RealReductiveGroup 𝔸 G` takes `𝔸` with a topology satisfying
`IsModuleTopology ℝ 𝔸`. Mathlib gives `Matrix m m R` the product topology of
`m → m → R` and does not register `IsModuleTopology ℝ` for it. The module registers two
global instances, for every finite type `m`:

- `instIsModuleTopologyMatrixReal m : IsModuleTopology ℝ (Matrix m m ℝ)`, transported
  from Mathlib's instance `IsModuleTopology.instPi` for `m → m → ℝ`
  (`inferInstanceAs`);
- `instIsModuleTopologyMatrixComplex m : IsModuleTopology ℝ (Matrix m m ℂ)`, by Mathlib's
  `isModuleTopologyOfFiniteDimensional` (a finite-dimensional Hausdorff topological vector
  space over a complete field carries the module topology; Mathlib does not make this a
  global instance).

Both are statements about the existing product topology; no new topology is introduced.
The groups `Langlands.GeneralLinear n ℝ = (Matrix (Fin n) (Fin n) ℝ)ˣ` and
`Langlands.GeneralLinear n ℂ` keep Mathlib's topology of units and its topological group
instance.

## Positivity

`Langlands.Shimura.AlgebraInvolution.IsPositive σ` asks
`0 < Tr_{𝔸/ℝ}(L_{σ(x) x})` for every `x ≠ 0`, where `L_y` is left multiplication by `y` on
`𝔸`. In both cases `σ` is `Langlands.Shimura.AlgebraInvolution.ofStar` over `ℝ`, which is
Mathlib's `star`, i.e. `Matrix.conjTranspose`; on real matrices this is the transpose.

- `trace_mulLeft_realMatrix n y`: `Tr_{M_n(ℝ)/ℝ}(L_y) = n · tr y`. Proof: the trace is
  computed in the basis of matrix units `(Module.Basis.singleton Unit ℝ).matrix`; the
  diagonal coefficient of `L_y` at the unit `E_{ij}` is `(y E_{ij})_{ij} = y_{ii}`
  (`Matrix.mul_single_apply_same`, with the Library's `Langlands.Shimura.matrix_repr_apply`
  for the coordinates), and summing over `i, j` gives `n · tr y`. It is the real
  counterpart of the Library's `Langlands.Shimura.trace_mulLeft_matrix`
  (`Tr_{M_n(ℂ)/ℝ}(L_y) = 2n · Re tr y`).
- `isPositive_ofStar_realMatrix n`: the transpose of `M_n(ℝ)` is positive. Proof: by the
  previous lemma the trace is `n · tr(xᴴ x)`; `tr(xᴴ x) ≥ 0` because `xᴴ x` is positive
  semidefinite (`Matrix.posSemidef_conjTranspose_mul_self`,
  `Matrix.PosSemidef.trace_nonneg`), and `tr(xᴴ x) ≠ 0` for `x ≠ 0`
  (`Matrix.trace_conjTranspose_mul_self_eq_zero_iff`). A positive trace forces `n > 0`,
  so the product is positive.
- `isPositive_ofStar_complexMatrix n`: the conjugate transpose of the real algebra
  `M_n(ℂ)` is positive; this is the Library's
  `Langlands.Shimura.trace_mulLeft_conjTranspose_mul_self_pos`.

## The instances

Both instances have the same shape:

| Field | `glReal n` | `glComplex n` |
|---|---|---|
| `𝔸` | `Matrix (Fin n) (Fin n) ℝ` | `Matrix (Fin n) (Fin n) ℂ`, a real algebra |
| `G` | `Langlands.GeneralLinear n ℝ` | `Langlands.GeneralLinear n ℂ` |
| `dagger` | `AlgebraInvolution.ofStar` (transpose) | `AlgebraInvolution.ofStar` (conjugate transpose) |
| `dagger_isPositive` | `isPositive_ofStar_realMatrix n` | `isPositive_ofStar_complexMatrix n` |
| `toUnits` | `MonoidHom.id`, since `G` is the unit group `𝔸ˣ` | same |
| `isEmbedding` | `Topology.IsEmbedding.id` | same |
| `equations` | `∅` | `∅` |
| `hull` | `⊤`, the whole unit group | `⊤` |

The remaining fields are immediate: every unit lies in `⊤` and the empty set of equations
imposes no condition (`mem_hull`); the image of `toUnits` is `⊤`, so it is open in the
hull (`isOpen_range`: its preimage in the hull is the whole space); and the image is
stable under `†` because `toUnits` is surjective (`dagger_mem_range`, with witness
`dagger.units g`).

Computation lemmas, in the namespaces `glReal` and `glComplex`:

- `dagger_eq`: the involution is `AlgebraInvolution.ofStar` (definitional);
- `dagger_apply`: `(glReal n).dagger x = xᵀ` (`Matrix.conjTranspose_eq_transpose_of_trivial`),
  `(glComplex n).dagger x = xᴴ` (definitional);
- `toUnits_eq`, `toUnits_apply`: `toUnits` is the identity;
- `equations_eq`, `hull_eq`: the equations are `∅` and the hull is `⊤`;
- `cartan_val`: as a matrix, the Cartan involution is `θ(g) = (g⁻¹)ᵀ` for `glReal n` and
  `θ(g) = (g⁻¹)ᴴ` for `glComplex n`. Proof: apply `Units.val` to the Library's
  `RealReductiveGroup.toUnits_cartan` and rewrite with `RealReductiveGroup.cartanUnits_val`,
  `toUnits_apply` and `dagger_apply`.

## Comparison with the source

- *`GL(n, ℝ)`.* `glReal n` is Wallach's Example 2.1.2 (1) verbatim in the data of the
  structure: `𝔸 = M_n(ℝ)` is Wallach's ambient algebra, the transpose is `g ↦ g*` on real
  matrices, there are no equations, the hull `GL(n, ℝ)` is `G_ℝ`, and `G = G₀ = G_ℝ`.
  `cartan_val` is Wallach's `θ(g) = (g⁻¹)*`.
- *`GL(n, ℂ)`.* Wallach realizes `GL(n, ℂ)` in `GL(2n, ℝ)` as the solutions of
  `gJ - Jg = 0`. The structure allows any finite-dimensional real algebra with a positive
  involution in place of `M_n(ℝ)`, and `glComplex n` takes the commutant of `J` itself,
  `M_n(ℂ)`, as `𝔸`; Wallach's equations are thereby built into `𝔸`, and none remain. The
  two realizations correspond as follows (this comparison is not formalized): identify
  `ℂⁿ` with `ℝ²ⁿ` through the real and imaginary parts of the coordinates. The real part
  of the standard Hermitian form is the Euclidean inner product, so `J` is orthogonal
  with `J² = -1`, i.e. `Jᵀ = -J`, as Wallach requires. Real-linear maps commuting with
  `J` are the complex-linear ones, so `M_n(ℂ)` is identified with
  `{X ∈ M_{2n}(ℝ) | XJ = JX}` as a real algebra and `GL(n, ℂ)` with Wallach's `G_ℝ`. The
  adjoint of a complex-linear map for the Hermitian form is also its adjoint for the real
  part of that form, so the conjugate transpose on `M_n(ℂ)` corresponds to the transpose
  on `M_{2n}(ℝ)`, and `θ(g) = (g⁻¹)ᴴ` (`cartan_val`) is Wallach's `θ(g) = (g⁻¹)*`.
- *Topology.* Wallach's groups carry the topology of `GL(n, ℝ)`, resp. `GL(2n, ℝ)`, a
  subspace of the matrix space. The instances use Mathlib's topology of units, the
  topology induced by `u ↦ (u, u⁻¹)`. For matrices this is the subspace topology, because
  inversion is continuous on invertible matrices; the module does not prove this and uses
  only the topology of units, which is what the structure requires.

## Relation to other Library modules

- `Langlands.Group.GL.Basic` defines `Langlands.GeneralLinear n R` as the abbreviation
  `Matrix.GeneralLinearGroup (Fin n) R`, the units of `Matrix (Fin n) (Fin n) R`; this is
  why `toUnits` is `MonoidHom.id`.
- The involution is `Langlands.Shimura.AlgebraInvolution.ofStar`
  (`Langlands.Shimura.Unitary.Involution`) and the positivity predicate is
  `Langlands.Shimura.AlgebraInvolution.IsPositive` (`Langlands.Shimura.Unitary.Positivity`),
  both imported through `Langlands.Algebra.PositiveInvolution` by
  `Langlands.Representation.RealReductive.Basic`.
- The general results of `Langlands.Representation.RealReductive.Basic` apply to both
  instances: for example `(glReal n).cartan` is a continuous involutive automorphism of
  `Langlands.GeneralLinear n ℝ` (`RealReductiveGroup.continuous_cartan`,
  `RealReductiveGroup.cartan_cartan`). Rewriting
  `RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self` with `toUnits_apply` and
  `dagger_apply` shows that `g ∈ (glReal n).maximalCompact` if and only if `gᵀ g = 1`, and
  `g ∈ (glComplex n).maximalCompact` if and only if `gᴴ g = 1`. The module does not state
  these equivalences as lemmas, and it does not identify these subgroups with `O(n)` and
  `U(n)` as compact groups.

## Sources

- N. R. Wallach, *Real Reductive Groups I*, Pure and Applied Mathematics 132, Academic
  Press, 1988, retained as `wallach-1988-real-reductive-groups-i`, SHA-256
  `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9` (PDF page = printed
  page + 20): §2.1.1 and Examples 2.1.2 (1) and (3), printed p. 42.

The place of these instances among the planned instances and statements is described in
the note `notes/representation/real-reductive-groups-design.md`, §1.4.
