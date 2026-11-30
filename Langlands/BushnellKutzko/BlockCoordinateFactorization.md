# Factorization of intertwining double cosets from block coordinates

The module `Langlands.BushnellKutzko.BlockCoordinateFactorization` proves the core theorem
`BlockCoordinates.exists_factorization`. Given block coordinates of a lattice chain and
abstract hypotheses on a subgroup `J` and a set `I`, it factors every element of `D ∩ I`
along an ascending word in the adjacent exchanges. In the application, `D` is `B_β^× = Aut_E(V)`
(`centralizerUnitGroup S.b`), `J` is the group of a simple type and `I` is its set of intertwining
elements. The conclusion has the shape of `PositiveDepthTypeHeckeFactorizationStatement`.

## Mathematical context

This is a double coset counterpart of BK93 (5.6.11)–(5.6.13) (Bushnell–Kutzko, *The
admissible dual of GL(N) via compact open subgroups*, 1993, printed pp. 191–193). There, the
support of the convolution `Ψ[w'] * Ψ[s]` along a reduced word `w' s` is computed in the Hecke
algebra of the auxiliary representation `λ'` of `U(𝔅) J¹_M` ((5.5.12)–(5.5.13), printed
pp. 185–186): (1.6.1) reduces `U(𝔅) J¹_M w' U(𝔅) s U(𝔅) J¹_M ∩ B^×` to
`U(𝔅) w' U(𝔅) s U(𝔅)`, which the Tits-system property (5.6.13) controls. Here there is no
auxiliary representation: the step along a letter is `BlockGrading.mul_swap_subset` for
`H = (D ∩ U(𝔄)) U¹(𝔄)`, and the passage from `H` to `J` is the hypothesis `hcoset` (a form of
(1.6.1)). For the square of the adjacent exchange `s = m(swap e i)`, an element
`g ∈ J s J s J ∩ I` is written `g = j c j'` with `j, j' ∈ J` and `c ∈ D ∩ I` (hypothesis
`hI`); then `c` also lies in `J s J s J`. The normal form hypothesis `hNF` puts `c` in a
double coset `U m(u) U`. Since the elements of `J ⊆ U(𝔄)` and `s` stabilize every lattice
`L_t` with `t ≢ i + 1 (mod e)`, so do `c` and then `m(u) ∈ U c U`, and `u` must be `1` or the
exchange itself (`eq_one_or_eq_adjSwap_of_rays`). Accordingly `g ∈ J` or `g ∈ J s J`.

## Definitions

- `LatticeChain.latticeStabilizer 𝓛 t`: the units `g` of `Aut_K(V)` with `g L_t ⊆ L_t` and
  `g⁻¹ L_t ⊆ L_t`. `unitFiltration_le_latticeStabilizer`: `U^n(𝔄)` lies in it.

## Statements

Cosets in a group `G`:

- `mem_mul_singleton_mul_iff`: `g ∈ A {w} B ↔ ∃ a ∈ A, ∃ b ∈ B, g = a w b`.
- `mul_mem_doubleCoset`, `mul_mem_tripleCoset`, `mem_tripleCoset_of_mul`: the double coset
  `J w J` and the set `J w J s J` are stable under left and right multiplication by `J`.

Affine permutations and monomial elements:

- `AffinePerm.le_adjSwap_of_le`: for `t ≢ i + 1 (mod e)`, `adjSwap e i` maps the ray
  `[t, ∞)` into itself.
- `BlockCoordinates.monF_swap_inv`: the monomial element of an adjacent exchange is an
  involution.
- `BlockCoordinates.monF_swap_mem_latticeStabilizer`: it stabilizes `L_t` for
  `t ≢ i + 1 (mod e)`.

`BlockCoordinates.exists_factorization` (**factorization from block coordinates**): let
`X : BlockCoordinates 𝓛 E e f` with `e ≠ 0`, write `m = X.monF` for its monomial elements and
`ε_t` for its block grading. Let `D`, `U`, `J` be subgroups and `I` a subset of `Aut_F(V)`
with:

- `U = D ∩ U(𝔄)`;
- `m(u) ∈ D` for every `u`, and, for every `c ∈ D`, every unit whose underlying
  endomorphism is the block-diagonal part `∑_{t=0}^{e−1} ε_t c ε_t` lies in `D` (`hdiag`);
- (`hcoset`) for `w, c ∈ D`: `c ∈ U¹(𝔄) w U¹(𝔄)` implies `c ∈ U w U`;
- `m(u) ∈ I` for every `u`;
- (`hNF`) every `c ∈ D ∩ I` lies in `U m(u) U` for some `u`;
- (`hI`) every `g ∈ I` is `j c j'` with `j, j' ∈ J` and `c ∈ D ∩ I`;
- (`hJ`) every element of `J` is `u x` with `u ∈ U` and `x ∈ U¹(𝔄)`, and `U ≤ J`;
- the monomial elements of the translations normalize `J`.

Then every `y ∈ D ∩ I` has `p` and a list `s₁, …, s_k` with `p ∈ D`, `p` normalizing `J`,
`p ∈ I`; every `sᵢ ∈ D` an involution in `I` with `J sᵢ J sᵢ J ∩ I ⊆ J ∪ J sᵢ J`;
`y ∈ J p s₁ ⋯ s_k J`; and `J (p s₁ ⋯ s_j) J s_{j+1} J ∩ I ⊆ J (p s₁ ⋯ s_{j+1}) J` for
`j < k`.

## Proof

By `hJ`, `J ⊆ H = unitProduct 𝓛 D` and `J ⊆ U(𝔄)`. The theorem applies
`AffinePerm.exists_factorization` (of `HeckeFactorizationAssembly`) to `m` with `B = D`,
starting from `y ∈ U m(u) U ⊆ J m(u) J` given by `hNF`. It checks its three hypotheses:

- translations: `m(shift e a)` lies in `D` and `I` and normalizes `J` by hypothesis;
- steps (for `2 ≤ e`): let `v ∈ affinePerm e` and `i : Fin e` with `v i < v (i + 1)`, and
  `s = m(swap e i)`. An element `g ∈ J m(v) J s J ∩ I` is `g = j c j'` with `j, j' ∈ J`,
  `c ∈ D ∩ I` (`hI`), and then `c ∈ J m(v) J s J ⊆ H m(v) H s H` (`mem_tripleCoset_of_mul`).
  Hence `c ∈ H m(v · swap e i) H` by `BlockGrading.mul_swap_subset`, whose hypotheses are
  `2 ≤ e`, `hdiag`, the ascent `v i < v (i + 1)`, `s ∈ D`, and the four monomial properties
  supplied by `isMonomial` and `isMonomial_inv`: `m(v)` for `v`, `m(v)⁻¹` for `v⁻¹`, `s` for
  the exchange and `s⁻¹` for its inverse. The intermediate contraction is: for `w ∈ D`, every
  `c ∈ D ∩ H w H` lies in `J w J`. Write the two `H`-elements as `μ₁ k₁` and `μ₂ k₂` with
  `μ₁, μ₂ ∈ U` and `k₁, k₂ ∈ U¹(𝔄)`, move the `μ`'s to the outside (`U(𝔄)` normalizes
  `U¹(𝔄)`), so that `μ₁⁻¹ c μ₂⁻¹ ∈ D ∩ U¹(𝔄) w U¹(𝔄)`, apply `hcoset` to `w` and to
  `μ₁⁻¹ c μ₂⁻¹`, and use `U ≤ J`. The premise `w ∈ D` is needed, as `hcoset` requires it.
  Here the contraction is applied to `w = m(v · swap e i)`, which lies in `D` by the
  hypothesis `m(u) ∈ D`. Then `g = j c j' ∈ J m(v · swap e i) J`;
- squares (for `2 ≤ e`): let `s = m(swap e i)`. An element `g ∈ J s J s J ∩ I` is
  `g = j c j'` with `j, j' ∈ J` and `c ∈ D ∩ I` (`hI`), and `c ∈ J s J s J`
  (`mem_tripleCoset_of_mul`), so `c ∈ U m(u) U` for some `u` by `hNF`. The elements of
  `J ⊆ U(𝔄)` and `s` stabilize every `L_t` with `t ≢ i + 1 (mod e)`
  (`monF_swap_mem_latticeStabilizer`), hence so do `c` and `m(u) = a⁻¹ c b⁻¹` with
  `a, b ∈ U ⊆ J`. By `IsMonomial.le_apply_iff` and the nondegeneracy of the grading
  (`nondegenerate`, using `0 < f` from `pos_f`), `u` maps each ray `[t, ∞)` with
  `t ≢ i + 1 (mod e)` onto itself, and `eq_one_or_eq_adjSwap_of_rays` gives `u = 1` (then
  `g ∈ J`) or `u = swap e i` (then `g ∈ J s J`).
