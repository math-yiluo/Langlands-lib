# Integral subgroups of split `Sp_{2n}` and `SO_{2n+1}` at finite places

The isometry group schemes of `Langlands.GroupScheme.FormIsometry` are locally of
finite type over their base. For the split groups `splitBC K b n` of
`Langlands.Global.ClassicalMatrixModel` over a number field `K`, this module defines at every
finite place `v` a compact open subgroup `integralSubgroup K b n v` of `G(K_v)`. Arthur's
globalization lemmas (J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups*, AMS Colloquium Publications 61, 2013, Lemma 2.3.2, p. 84) ask for
vectors fixed by a special maximal compact subgroup of `G(K_v)`. These subgroups are
hyperspecial, hence special, at every finite place, including the places above `2` (see
below). The module defines the subgroups and their membership criterion. It does not prove
that they are hyperspecial.

## Instances

- `FormIsometry.locallyOfFiniteType_groupScheme J sl`: the isometry group scheme
  `FormIsometry.groupScheme J sl` is locally of finite type over its base. Its structure
  morphism is the closed immersion into `GL_n` (`Corepresented.isClosedImmersion_cutHom`)
  followed by the structure morphism of `GL_n`, which is smooth
  (`GeneralLinear.smoothStatement`, module `Langlands.GroupScheme.GeneralLinearSmoothProof`).
  A closed immersion is locally of finite type, and so is a smooth morphism, so the
  composite is too.
- [`SplitBCSameLeviIntertwining`](SplitBCSameLeviIntertwining.md) provides
  `isAffine_splitBC K b n` and `locallyOfFiniteType_splitBC K b n` for `splitBC K b n`.
  Instance search does not find the general ones through the abbreviation,
  because the base ring is written `CommRingCat.of K`. These instances are what the Library's
  quotient `L²` spaces need (module `Langlands.Automorphic.GroupSchemeQuotientL2`).

## The scaling matrix

- `scaleEntry K b n i` is `2` when `b = .oddSO` and `i < n`, and `1` otherwise.
  `scaleEntry_ne_zero` holds because `K` has characteristic zero.
- `scaleUnit K b n : GL (SplitBC.Index b n) K` is the diagonal matrix
  `D = diag (scaleEntry K b n)`.

## The integral subgroup

- `scaledMatrixHom K b n v : PlaceGroupPoints K (splitBC K b n) (.inr v) →* GL_N(K_v)` sends
  a point `g` to `D g D⁻¹`. Here `g` is viewed as a matrix through
  `FormIsometry.affinePointsEquiv`, and `D` is `scaleUnit K b n` with its entries mapped into
  `K_v`.
- `integralSubgroup K b n v` is the preimage under `scaledMatrixHom K b n v` of
  `FiniteAdelicGL.localIntegral K N v = GL_N(𝒪_v)`. So it consists of the `g` with
  `D g D⁻¹ ∈ GL_N(𝒪_v)`; equivalently, it is the stabilizer in `G(K_v)` of the lattice
  `D⁻¹ 𝒪_vᴺ`.
- `mem_integralSubgroup_iff`: `g` lies in it exactly when all entries of `D g D⁻¹` and of its
  inverse lie in `𝒪_v` (`v.adicCompletionIntegers K`).

## Why the scaling

Write `J = SplitBC.gram b n`.

- For `b = .sp`, `J` is antidiagonal with entries `±1`, so it is a unimodular alternating form
  on `𝒪_vᴺ`. Here `D = 1`, and `integralSubgroup K .sp n v = Sp_{2n}(𝒪_v)` is the group of
  `𝒪_v`-points of the Chevalley group scheme `Sp_{2n}` over `𝒪_v`. This subgroup is
  hyperspecial.
- For `b = .oddSO`, `J` is antidiagonal with all entries `1`. The quadratic form is
  `q(x) = xᵀ J x = 2 Σ_{i<n} x_i x_{2n-i} + x_n²`. The Chevalley form of `SO_{2n+1}` is
  `q₀(y) = Σ_{i<n} y_i y_{2n-i} + y_n²`. Then `q(x) = q₀(D x)`, so `g ↦ D g D⁻¹` maps
  `SO(q)(K_v)` isomorphically onto `SO(q₀)(K_v)`. It carries `integralSubgroup K .oddSO n v`
  onto `SO(q₀)(K_v) ∩ GL_N(𝒪_v)`, the group of `𝒪_v`-points of the smooth reductive Chevalley
  group scheme `SO(q₀)` over `𝒪_v`. That group is hyperspecial (J. Tits, *Reductive groups
  over local fields*, in *Automorphic Forms, Representations and L-Functions*, Proc. Sympos.
  Pure Math. 33, part 1, 1979, §3.8.1).
- When `v ∤ 2`, `D ∈ GL_N(𝒪_v)` and the subgroup is just `G(K_v) ∩ GL_N(𝒪_v)`. When `v | 2`,
  the form `q` on `𝒪_vᴺ` reduces modulo `v` to `x_n²`, which is degenerate. The scaled
  lattice `D⁻¹ 𝒪_vᴺ` is the one on which `q` is the Chevalley form. This is why the module
  uses it.
