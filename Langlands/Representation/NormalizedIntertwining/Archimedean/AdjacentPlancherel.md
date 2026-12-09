# The opposite Plancherel scalar for an adjacent transposition

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentPlancherel`,
namespace `Langlands.NormalizedIntertwining.Archimedean`. The module states the result and
does not prove it.

## Statement

Let `F = ℝ` or `ℂ` with its archimedean data `S` (`realParameterSystem` or
`complexParameterSystem`): Langlands parameters of blocks, pair `L` factors as reciprocals
of entire functions, pair `ε` factors and the self-dual measures `S.selfDualMeasure a` for
the additive characters `ψ_a`, `a ∈ Fˣ`.

* `oppositeLProduct S xs ys c z` is
  `L(c + z, xs × ys^∨)⁻¹ · L(c - z, ys × xs^∨)⁻¹`, written with the entire reciprocals
  `(S.pairL xs (ys.map S.dual)).denominator` and `(S.pairL ys (xs.map S.dual)).denominator`.
* `adjacentWeylSquare k k'` is the product `w̃(r, rB) · w̃(r, B)` in `GL_N(F)` of the signed
  Weyl lift (`weylRepresentative`) of the transposition `r = (k k')` of the blocks of the
  shape `B` and the signed lift of the same transposition for the permuted shape `rB`.
* `AdjacentPlancherelLocal S a scale π k k'`, for blocks `π` of the shape `B`, indices
  `k, k'` and `scale ≥ 0`, says the following. Let `r = (k k')`, let `ds` be Langlands
  parameters of the blocks (`IsBlockParameters S π ds`), let `P` be a presentation of
  `M(r, π, s)` and `Q` a presentation of `M(r, rπ, rs)`, each given by the convergent
  intertwining integral for the measure self-dual for `ψ_a` in a deep chamber
  (`IsUnnormalizedPresentation (S.selfDualMeasure a)`). Then for every `s` at which `P` is
  regular and `Q` is regular at `rs`, every `K`-finite `f ∈ I(π, s)` and every
  `g ∈ GL_N(F)`, with `z = s_k - s_k'`,

  ```
  L(z, ds_k × ds_k'^∨)⁻¹ L(-z, ds_k' × ds_k^∨)⁻¹ · (Q(rs) (P(s) f))(g)
    = L(1 + z, ds_k × ds_k'^∨)⁻¹ L(1 - z, ds_k' × ds_k^∨)⁻¹ · (scale²)^(n_k n_k') · f(w̃² g),
  ```

  where `n_k`, `n_k'` are the sizes of the blocks `k`, `k'` and `w̃²` is
  `adjacentWeylSquare k k'`.
* `AdjacentPlancherelAt S a scale` asks this for every block shape, every family of
  irreducible admissible blocks and every adjacent pair `k' = k + 1`.
* `AdjacentPlancherelStatement` is
  `AdjacentPlancherelAt realParameterSystem 1 1 ∧ AdjacentPlancherelAt complexParameterSystem 1 1`:
  the identity for the standard character `ψ_1` and its self-dual measure (Lebesgue measure
  `dx` on `ℝ`, twice Lebesgue measure `2 dx dy` on `ℂ`), with `scale = 1`.

Where the four reciprocal `L` factors are nonzero, the identity says that
`M(r, rπ, rs) M(r, π, s)` is the scalar
`L(z) L(-z) / (L(1 + z) L(1 - z))` times the left translation of the argument by `w̃²`. For an
adjacent pair, `w̃²` is the diagonal matrix with entry `(-1)^(n_k')` on the coordinates of
the block `k`, `(-1)^(n_k)` on those of the block `k'` and `1` elsewhere. It is central in the
Levi subgroup and has square one, so on irreducible blocks `f(w̃² g)` is `± f(g)`.

## Mathematical content

For irreducible admissible `π_k`, `π_k'`, the composite of the standard intertwining
operator for the parabolic of type `(n_k, n_k')` with the operator for the opposite parabolic
is a scalar, the inverse of Harish-Chandra's Plancherel density. Arthur (1989), Theorem 2.1,
printed pp. 28–29, constructs normalizing factors with the functional equation (R2), and §3,
printed pp. 31–38, proves it for real groups with Langlands' factors (3.2), printed
pp. 33–34. These are quotients of Artin `L` functions of the Langlands parameter composed
with the contragredient of the adjoint action on the dual unipotent radicals, with measures
on the radicals fixed by an invariant form (printed pp. 32–33). On printed p. 36 he reduces (R2) to tempered `π` at
imaginary parameter, where it is the identity (3.5) between the opposite composite and
`|r_{P̄|P}(π)|²`. His Proposition 3.1, printed p. 36, gives that identity from Harish-Chandra's
formula for the Plancherel density, with a sign `ε_π` and with his normalization of the
measures on the two unipotent radicals. For `GL_n` and the parabolic of type `(n_k, n_k')`,
the `L` functions in (3.2) are the pair factors of `π_k` and `π_k'^∨`. Shahidi (1985), §3, printed pp. 988–991 (Theorem 3.1 and its Corollary,
pp. 990–991), expresses the real local coefficients of generic representations by the same
Artin factors.

Mœglin–Waldspurger (1989), §I.1, printed p. 607, normalize by
`r(w, π, s) = ∏ L(s_i - s_j, π_i × π_j^∨) / (L(1 + s_i - s_j, π_i × π_j^∨) ε(s_i - s_j, π_i × π_j^∨, ψ))`
over the inversions of `w`, with the measures self-dual for `ψ`. For the adjacent
transposition `r` the composite `N(r, rπ, rs) N(r, π, s) = 1` of §I.1 (1) is therefore
`M(r, rπ, rs) M(r, π, s) = r(r, rπ, rs) r(r, π, s)`. Comparing this with the statement here,
the two quotients of `L` factors are the same. The reciprocal product of the two `ε` factors
gives a central sign and the product of the two coordinate measure scales. In the
realization of `M` by the signed Tits lifts `weylRepresentative` and the integral
`IsIntertwiningIntegral` of `Langlands.NormalizedIntertwining.Archimedean` (module `Basic`),
the sign acts by precomposition with left multiplication by `w̃²`, giving `f(w̃² g)` as in
the displayed identity, and the scales give `(scale²)^(n_k n_k')`. The left change of
compact picture under a Weyl lift is Arthur (1989), §1 (J5), printed p. 27; the self-dual
measure, the normalizing quotient and the cocycle are Mœglin–Waldspurger (1989), §I.1,
printed p. 607. The statement fixes `ψ_1` and its self-dual measure. Other characters change
the measures by a positive factor on each of the `n_k n_k'` root coordinates of each radical.

For `GL_2` and two characters of `F^×` the statement is the rank-one calculation of the
opposite composite as a quotient of Gamma functions, which Arthur records through (3.3) and
(3.4), printed p. 35, and the absolute values on printed pp. 36–37.

## Sources

* J. Arthur, *Intertwining operators and residues I. Weighted characters*, J. Funct. Anal.
  84 (1989), 19–84: Theorem 2.1 (R2), printed pp. 28–29; §3, printed pp. 31–38, in particular
  (3.3)–(3.4) on p. 35 and (3.5)–(3.6) with Proposition 3.1 on p. 36.
* C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), 605–674, §I.1, printed pp. 606–608.
  [Article](https://www.numdam.org/articles/10.24033/asens.1595/)
* F. Shahidi, *Local coefficients as Artin factors for real groups*, Duke Math. J. 52 (1985),
  973–1007, §3, printed pp. 988–991, Theorem 3.1 and Corollary, pp. 990–991.
