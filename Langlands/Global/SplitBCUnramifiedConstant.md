# Unramified data of the same-Levi intertwining integrals of split `Sp_{2n}` and `SO_{2n+1}`

Module `Langlands.Global.SplitBCUnramifiedConstant`, namespace
`Langlands.Global.ClassicalMatrixModel`. The module contains definitions only. They are the local
objects at a finite place `v` that enter the formula of Gindikin–Karpelevich for the same-Levi
intertwining integral. That formula, multiplied over the finite places `v ≠ u`, is stated in
`SplitBCUnramifiedGindikinKarpelevichStatement` (module
`Langlands.Global.SplitBCUnramifiedGindikinKarpelevichStatement`).

## Source

- J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
  groups*, AMS Colloquium Publications 61 (2013), §2.3, pp. 84–85. The factorization
  (2.3.13)–(2.3.14) of the global intertwining operator over the places `v` uses, without
  spelling it out, the action of the local operators on unramified vectors at almost every `v`.
- R. P. Langlands, *Euler products* (1971), and W. Casselman, *The unramified principal series of
  p-adic groups I*, Compositio Math. 40 (1980), Theorem 3.1 (formula of Gindikin–Karpelevich).
  Let `B` be a Borel subgroup containing the split torus `T`, and `K` a hyperspecial maximal compact
  subgroup in good position relative to `T`. Let `χ` be an unramified character of `T`, and `f°`
  the `K`-fixed vector of `Ind_B^G χ` (normalized induction) with `f°(1) = 1`.
  In the absolute convergence region `|χ(α^∨(ϖ))| < 1` for every moving root,
  `∫_{N_{B'} ∩ N̄_B} f°(n) dn = ∏_α (1 - q⁻¹ χ(α^∨(ϖ))) / (1 - χ(α^∨(ϖ)))`. The product runs over
  the roots `α` of `B` with `-α` a root of `B'`. The measure gives the `𝒪`-points volume `1`.

## Conventions

The matrix model is `SplitBC.points b n F` for a `p`-adic field `F`, of size `N = 2n` (`b = .sp`)
or `N = 2n + 1` (`b = .oddSO`), with indices `SplitBC.Index b n = Fin N` and `k' = rev k`. The
diagonal torus is `diag(a_1, …, a_n, (1), a_n⁻¹, …, a_1⁻¹)`. Roots are indexed as in
`SplitBCArthurMeasure.roots`: a position `q = (i, j)` stands for the root `diag(d) ↦ d_i / d_j`,
and the positions `(i, j)` and `(j', i')` give the same root, of which one is kept. A root lies in
a subgroup `H` when its root group `s ↦ expMat (s • rootVector b n F q)` does
(`ArthurMeasure.MatrixIn`).

For `t ∈ (ℂˣ)^n`, `χ_t` is the unramified character
`diag(a_1, …, a_n, …) ↦ ∏_{i < n} t_i^{ord a_i}` of the diagonal torus.

At a finite place `v`, `F_v = CompletionPadic.padicField v` is the `p`-adic field of `K_v`. It is
identified with `placeCompletion K (.inr v)` by `finiteCompletionEquiv v`, and the matrix model
over `F_v` is identified with `G(K_v)` by `finitePointsHomeomorph`. For a chamber weight `e` of the
cuts `c`, the local chamber parabolic is the one of the label `-e`. Its points are the
`K_v`-points of the global parabolic `P_e` (`Langlands.Global.SplitBCChamberLocalization`).

## Definitions

Over an arbitrary `p`-adic field `F` (section `Local`):

- `localLevi b F c = (SplitBC.standardParabolic (b := b) F c).M`: the standard Levi subgroup `M`
  of the cuts `c`.
- `localChamberParabolic F he = SplitBC.chamberParabolic F c (fun x => -e x)
  he.isChamberLabel_neg`: the local chamber parabolic `Q` of the label `-e`, with Levi `M`.
- `localMovingRoots F he he'`: the roots `β` of `N_{Q'}` that are not roots of `N_Q`
  (`ArthurMeasure.movingRoots` for the root vectors `SplitBCArthurMeasure.rootVector`), with
  `Q`, `Q'` the local chamber parabolics of `-e`, `-e'`. Since `Q` and `Q'` have the same Levi,
  these are the roots of `N_{Q'} ∩ N̄_Q`, the group over which the intertwining integral runs.
- `leviBorel b F c`: the elements of `M` that are upper triangular matrices, which form the Borel
  subgroup `B_M` of `M`.
- `chamberBorelRoots F he`: the positions of the roots of `B_Q = B_M N_Q`. These are the positions
  `q = (i, j)` with `i < j` whose root group lies in `M`, together with the positions whose root
  group lies in `N_Q`.
- `leviIntegralSubgroup b F v eF heF heF' c`: for `F` identified with `K_v` by `eF`, the subgroup
  `K_M` of the elements of `M` that `finitePointsHomeomorph v F eF heF heF'` maps into
  `integralSubgroup K b n v`. That integral subgroup is hyperspecial at every finite place
  (`Langlands.Global.ClassicalIntegralSubgroup`).

These are stated over a general `F` and then applied to `F_v`. If they were written directly at
`F_v`, Lean would take the topology of `v.adicCompletion K` on the matrix model, not the canonical
topology of the `p`-adic field.

At a finite place `v`:

- `coordinateValue b n t k ∈ ℂˣ`: the value of `χ_t` at the cocharacter that puts a uniformizer in
  the coordinate `k`. It is `t_k` for `k < n`, `t_{k'}⁻¹` for `k' < n`, and `1` at the middle
  coordinate of `SO_{2n+1}`.
- `corootValue b n t q = χ_t(α^∨(ϖ))` for the root `α` at the position `q = (i, j)`, with
  `y_k = coordinateValue b n t k`:
  - `y_i` if `b = .sp` and `j = i'`: the long roots `±2e_k` of `Sp_{2n}`, with coroot `±e_k^∨`;
  - `(y_i / y_j)^2` if `b = .oddSO` and `i` or `j` is the middle coordinate `n`: the short roots
    `±e_k` of `SO_{2n+1}`, with coroot `±2e_k^∨`;
  - `y_i / y_j` otherwise: the roots `±e_k ± e_l`, with coroot `±e_k^∨ ± e_l^∨`.
- `unramifiedConstant v μF he he' t`: for the self-dual Haar measure `μF` of a character of `K_v`,
  ```
  (localIntegralVolume v μF he he').toReal *
    ∏_{β ∈ localMovingRoots F_v he he'} (1 - q_v⁻¹ z_β) / (1 - z_β),
  z_β = (corootValue b n t β)⁻¹,
  ```
  with `q_v = placeResidueCard v`. Here `z_β = χ_t((-β)^∨(ϖ))`, and `α = -β` runs over the roots of
  `B_Q` with `-α` a root of `N_{Q'}`. When `|z_β| < 1` for all these roots,
  the Gindikin–Karpelevich formula identifies the displayed expression with the integral
  over `(N_Q ∩ N_{Q'}) \ N_{Q'}` of the normalized `K_v`-fixed vector of `Ind_{B_Q}^G χ_t` against
  Arthur's measure for `μF`. The first factor is the volume of `(N_Q ∩ N_{Q'})(𝒪_v) \ N_{Q'}(𝒪_v)`
  for that measure (`localIntegralVolume`), which replaces the volume `1` of the normalization
  above. With `L(s, z) = (1 - q_v^{-s} z)⁻¹`, each factor of the product is
  `L(0, z_β) / L(1, z_β)` in the convergence region. The rational expression
  supplies a meromorphic continuation beyond this region. Lean's division by
  zero specifies a function value even at a vanishing denominator. Such a value
  has no interpretation here as a continued value at a pole.
- `chamberSatakeCharacter v he t : M → ℂ`, with `ord(k) = ord_v m_{kk}` (`placeOrd`, read through
  `finiteCompletionEquiv v`):
  ```
  m ↦ (∏_{i < n} t_i^{ord(i)}) * ∏_{(i, j) ∈ chamberBorelRoots F_v he} q_v^{-(ord(i) - ord(j)) / 2}.
  ```
  On `B_M` this is the character `χ_t δ_{B_Q}^{1/2}`, since `|d_i / d_j| = q_v^{-(ord d_i - ord d_j)}`
  for the root at `(i, j)`. As `δ_{B_Q} = δ_{B_M} δ_P` on `B_M`, where `P` is the global parabolic
  with local points `Q`, the function `b k ↦ θ(b)` of `HasSphericalEigencharacter` for this `θ` is
  the `K_M`-fixed vector of the normalized induced representation `Ind_{B_M}^M (χ_t δ_P^{1/2})`.
  The spherical Hecke condition compares eigenvalues of this auxiliary vector
  with those of the fixed slices `m ↦ φ_λ(y ι_v(m))`. It imposes the Borel
  transformation law on the auxiliary vector only. Removing the factor
  `δ_Q^{1/2}` from the slices gives the normalized inducing convention, in
  which `t` includes the `λ` twist.
