# The tempered L-parameter of a representation of a standard Levi subgroup

## Source

- J. Arthur, *The endoscopic classification of representations: orthogonal and
  symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, p. 80 (PDF p. 96). A
  Levi subgroup and its parameter have parallel decompositions
  `M ≅ GL(N'_1) × ⋯ × GL(N'_{r'}) × G_-` and `φ = φ'_1 × ⋯ × φ'_{r'} × φ_-` (2.3.4), each
  general linear factor of `M` embedded diagonally as `g ↦ g × g^∨`. So in the standard
  representation of the dual group the weight spaces of a block carry `φ'_k` and its dual,
  and the zero weight space carries `φ_-`. Arguing by induction on `N`, Arthur assumes the
  local classification of Theorem 1.5.1 for `G_-`, so that each `π` of `M` lies in a unique
  L-packet `Π_φ`, with the local Langlands correspondence for `GL(N)` on the general linear
  factors; then `r_{P'|P}(π_λ) = r_{P'|P}(φ_λ)` (2.3.5).
- The same source, p. 83 (PDF p. 99), Proposition 2.3.1, and its proof on pp. 83–87: `π` is
  tempered with parameter `φ`, the packet of `φ_-` is the one attached by the local
  classification in lower degree, and the normalizing factor `r_{P'|P}(π_λ)` is computed from
  `φ`.

## Definitions

- `EvenOrthogonal.Cuts.width_pos` (a theorem): every block of a set of cuts `c` of `m` has
  positive width. `EvenOrthogonal.Cuts.widthPNat c k` is the width of the block `k` as an
  element of `ℕ+`.
- `SplitBC.Family.index b m : Classification.Index Q` is the index of the packet systems for
  `SplitBC.points b m`: `Index.sp m` for `Sp_{2m}` (standard degree `2m + 1`) and
  `Index.oddSO m` for `SO_{2m+1}` (standard degree `2m`).
- `SplitBC.IsTemperedLeviParameter F b c cGL L ψ e X π τ σ : Prop`, for
  - a p-adic field `F`, the family `b` of `Sp_{2n}` or `SO_{2n+1}`, cuts `c` of `n`, so that
    the standard Levi subgroup is `M = ∏_{k ∈ c.ends} GL_{width k}(F) × G_-(F)` with
    `G_- = SplitBC.points b (n - c.last) F`;
  - a map `cGL : Correspondence.FullMap F` from Weil–Deligne classes to representations of
    the general linear groups;
  - a local packet system `L : Classification.LocalSystem (localWeilGroup F)` and a
    parameter `ψ` of the index `b.index (n - c.last)`;
  - an identification `e` of the group of the packet at the key of `ψ` in the table
    `L.table (b.index (n - c.last)).extension` with `G_-(F)`;
  - the weight spaces `X : Weight n → Σ d, LRep .nonarchimedean (ClassicalReflection.Tower.base F) d`
    of the standard representation of the dual group, the argument of
    `ArthurNormalization.BlockPairs` (module
    [ClassicalBlockPairs](ClassicalBlockPairs.md)); its values are parameters in matrix form
    over `Tower.base F = weilSubgroup F (baseExtension F)`, a model of `W_F`;
  - a representation `π` of `(SplitBC.standardParabolic F c).M`, representations `τ_k` of
    `GL_{width k}(F)` and a representation `σ` of `G_-(F)`.

  It is the conjunction of:
  1. `IsInducingModel F b c π τ σ` (module [ClassicalInducingModel](ClassicalInducingModel.md)):
     `π` is isomorphic to `(⊗_k τ_k) ⊗ σ` through the standard identification of `M`.
  2. For every block `k` and every coordinate `i` of `k` (`c.start k ≤ i < k`) there are
     parameters `φ, φ'` of dimension `width k` with `X (restrict (BC.level b c) (axis i)) = φ`
     and `X (restrict (BC.level b c) (-axis i)) = φ'`, such that `φ` is tempered
     (`TemperedL`), `φ'` has the L-class of the dual `dualL φ`, and `φ` is the L-parameter of
     `τ_k` under `cGL` through the identification `baseWeilEquiv F : localWeilGroup F ≃
     Tower.base F` (`IsGLParameterOf`, module [ClassicalGLParameter](ClassicalGLParameter.md)).
  3. The zero weight space is `X 0 = φ₀` of the standard degree of `G_-`, and there is a
     parameter `φ` over the Weil group of the index with
     `RepresentsTemperedParameter (b.index (n - c.last)) ψ φ` (module
     [ClassicalPacketOccurrence](ClassicalPacketOccurrence.md): `ψ` is the class of a tempered
     Arthur parameter whose restriction is `φ`) and
     `φ(w, x) = φ₀(baseWeilEquiv F (CoTempered.ground _ w), x)` for all `w` and `x ∈ SL₂(ℂ)`.
  4. `RepresentsOccurrence (L.table _) (key ψ) e σ` (same module): through `e`, `σ` is
     isomorphic to the model of a member of the packet of `ψ`.

## Notes

- The residual component `φ₀` that enters the normalizing factor through `X 0` is the
  parameter of the same `ψ` whose packet contains `σ`. The predicate places `σ` in that
  packet; it does not describe `σ` by an intertwining identity.
- `X (-e_i)` is pinned only up to L-class, by the dual of `X (e_i)`; the normalizing
  factors of `BlockPairs` depend on the weight spaces only through their equivalence
  classes.
- The predicate places no condition on `cGL` or on `L`. A statement using it adds
  `Correspondence.IsFullCorrespondence F cGL` and the conditions on the packet system
  (character relations in lower degree, compatibility of its transfers with the standard
  lift) as separate hypotheses.
- For `Sp_{2n}` and `SO_{2n+1}` the Weil group of the index is `localWeilGroup F` and
  `CoTempered.ground` is the identity on it; the composite with `baseWeilEquiv F` is the
  identification of `localWeilGroup F` with `Tower.base F` used for the general linear
  blocks.
