# The normalized intertwining coefficients from the normalized intertwining operators: proof

The module `Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCoefficientReductionProof`
proves

`kpNormalizedIntertwiningCoefficientReduction : KPNormalizedIntertwiningCoefficientReduction.{u}`,

that is, `KPNormalizedIntertwiningExistenceStatement → KPNormalizedIntertwiningCoefficientStatement`
(module `Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCoefficientReductionStatement`,
whose page explains both statements). The theorem is conditional on the existence of the
normalized intertwining operators; it does not prove `KPNormalizedIntertwiningCoefficientStatement`
outright.

Notation: `z_p(ν) = n(ν_{p.1} - ν_{p.2})` for `p = (i, j)`, `N(w)` the set of pairs `p` with
`p.1 < p.2` and `w p.2 < w p.1`, `S(λ)` the strip of the statements, and "the `Λ` values are
analytic at `ν`" means that `Λ_p` is analytic at `1 + z_p(ν)` and `Λ'_p` at `1 - z_p(ν)` for every
`p ∈ N(w)`.

## Complex analysis (namespace `NormalizedCoefficient`)

- `differentiableAt_prod`: a finite product of functions differentiable at a point is
  differentiable there (induction on the finite set).
- `exists_clearing` (local clearing of poles). Let `L p` (`p ∈ N`) be meromorphic on `ℂ` and `u p`
  entire functions on `ℂʳ`, and fix `x`. For each `p` choose `m_p` with
  `(s - u p x)^{m_p} L p (s)` analytic at `u p x` (the definition of `MeromorphicAt`). Then
  `q(ν) = ∏_p (u p ν - u p x)^{m_p}` is entire, `φ(ν) = ∏_p (u p ν - u p x)^{m_p} L p (u p ν)` is
  differentiable near `x` (each factor is an analytic function composed with `u p`), and
  `φ = q · ∏_p L p ∘ u p` everywhere. The function `q` is nonzero wherever `u p ν ≠ u p x` for all
  `p`, and near `x`, `L p` is analytic at `u p ν` unless `u p ν = u p x` (a meromorphic function
  is analytic on a punctured neighbourhood, `MeromorphicAt.eventually_analyticAt`).
- `eq_of_eq_on_open` (identity theorem). Hypotheses: `L p`, `L' p` (`p ∈ N`) meromorphic on `ℂ`;
  `u p`, `u' p` entire with, for every `x`, the set `R_x` of `ν` with `u p ν ≠ u p x` and
  `u' p ν ≠ u' p x` for all `p ∈ N` dense; `M` meromorphic on all of `ℂʳ` with domain of
  holomorphy `DM` (`IsMeromorphicOn`: `DM` open dense, `M` holomorphic there, and a local quotient
  of holomorphic functions at every point of `ℂʳ`, inside `DM` or not); `H` holomorphic on a convex open set `S`; `V` open with `V ∩ S` nonempty.
  Write `P = ∏_p L p ∘ u p`, `Q = ∏_p L' p ∘ u' p`, `Φ = P M - Q H`, and `A(ν)` for "all
  `L p` analytic at `u p ν` and `L' p` at `u' p ν`". If `Φ = 0` at the points of
  `V ∩ S ∩ DM` satisfying `A`, then `Φ = 0` at the points of `S ∩ DM` satisfying `A`.

  Proof. Let `Z` be the set of points `x` near which `Φ = 0` at every point of `DM` satisfying
  `A`; `Z` is open and contains `V ∩ S`. Since `S` is convex, hence connected, it suffices that
  `closure Z ∩ S ⊆ Z` (`IsPreconnected.subset_of_closure_inter_subset`). Let `x` be such a point.
  `isMeromorphicOn_iff` gives an open connected `W ∋ x` and holomorphic `g`, `k` on `W` with `g`
  not identically zero and `g M = k` on `DM ∩ W`; `exists_clearing` gives `q, φ` for `(L, u)` and
  `q', φ'` for `(L', u')` at `x`. Take a ball `B` about `x` inside `W ∩ S` on which `φ`, `φ'` are
  holomorphic and the analyticity alternatives of `exists_clearing` hold; then `A` holds on
  `B ∩ R_x`. With `G = g q q'` and `Ψ = φ q' k - g q φ' H`, which is holomorphic on `B`, one has
  `G Φ = Ψ` on `B ∩ DM` (an algebraic identity using `φ = q P`, `φ' = q' Q`, `g M = k`). A point
  `z ∈ Z ∩ B` exists since `x ∈ closure Z`; near `z`, `Ψ = G Φ = 0` on the open dense set
  `DM ∩ R_x`, hence `Ψ = 0` near `z` by continuity, and `Ψ = 0` on the ball `B`
  (`eqOn_zero_of_convex_of_eventuallyEq_zero`). So `Φ = 0` on `O ∩ {G ≠ 0}`, `O = B ∩ DM ∩ R_x`.
  `G` is holomorphic on `W` and nonzero at some point (a point of `W ∩ R_x` where `g ≠ 0`, from
  `exists_ne_zero_of_isOpen_subset`), so `O ∩ {G ≠ 0}` is dense in `O`
  (`subset_closure_inter_ne_zero`), and `O` is dense in `B ∩ DM`. At a point `y ∈ B ∩ DM`
  satisfying `A`, `Φ` is continuous (the `L` values are analytic there, `M` is holomorphic on
  `DM`, `H` on `S`), so `Φ(y) = 0`. Hence `x ∈ Z`.
- `dense_inversions_root_ne`: for `n ≠ 0` the points `ν` with `z_p(ν) ≠ z_p(x)` for every
  `p ∈ N(w)` are dense (a finite intersection of open dense sets, `DivisorPairing.dense_root_ne`);
  this is the density hypothesis of `eq_of_eq_on_open` for `u p ν = 1 + z_p(ν)` and
  `u' p ν = 1 - z_p(ν)`.
- `differentiable_inv_borelHeightCharacter`: `ν ↦ ‖t‖^{-wν}` (the inverse of
  `borelHeightCharacter (fun k => ν (w⁻¹ k)) t`) is entire, since `borelHeightCharacter` is the
  exponential of a linear form (`borelHeightCharacter_eq_exp_sum`) and never vanishes.
- `exists_coefficient_of_normalized` (the cover-free step). Let `Λ_p`, `Λ'_p` (`p.1 < p.2`) be
  meromorphic on `ℂ`, `M` meromorphic on `ℂʳ` with domain of holomorphy `DM` (`IsMeromorphicOn`),
  `I`, `Nv` functions of `ν` and `t` ideles with
  `I(ν) = ‖t‖^{wν} M(ν)` on the dominant region, `Nv` holomorphic on `S(λ)`, and
  `(∏ Λ_p(1 + z_p)) I = (∏ Λ'_p(1 - z_p)) Nv` on the dominant region where the `Λ` values are
  analytic. Then `h(ν) = ‖t‖^{-wν} Nv(ν)` is holomorphic on `S(λ)` and
  `(∏ Λ_p(1 + z_p)) M = (∏ Λ'_p(1 - z_p)) h` on `S(λ) ∩ DM` where the `Λ` values are analytic.
  This is `eq_of_eq_on_open` with `S = S(λ)` (open and convex,
  `NormalizedIntertwiningOperator.isOpen_strip`, `NormalizedIntertwiningOperator.convex_strip`),
  `V` the dominant region (open, `isOpen_setOf_isKPEisensteinDominant`), which meets `S(λ)` at
  the point `λ + Re ν = (0, -2, -4, …)` (`NormalizedIntertwiningOperator.dominant_basePoint`,
  `NormalizedIntertwiningOperator.mem_strip_of_dominant`), and on `V` the identity follows by
  substituting `I = ‖t‖^{wν} M` and dividing by `‖t‖^{wν} ≠ 0`.

## The cover

- `kpNormalizedIntertwiningCoefficientProperties_of_existence`: from
  `KPNormalizedIntertwiningExistenceProperties` to `KPNormalizedIntertwiningCoefficientProperties`
  for a cover given by restricted-product cocycle data. Given `μ`, the data and a continuation
  `M`, take a family `N` for `μ`, the flat family `F = flatBorelFamily` through `f`
  (`isFlatBorelFamily_flatBorelFamily`), for a point `g` an Iwasawa diagonal `t` of its image
  (`exists_isBorelIwasawaDiagonal`), and apply `exists_coefficient_of_normalized` with
  `I(ν) = I_w(F ν)(g)`, `Nv(ν) = N w (F ν) g` and the meromorphy of the completed L-functions
  (`HeckeCharacter.IsCompletedLFunction`). The continuation hypothesis of the coefficient
  statement, applied to `F` and `t`, gives `I = ‖t‖^{wν} M` on the dominant region, and
  `IsKPNormalizedIntertwiningFamily` gives the holomorphy of `Nv` and the identity for `I`.
- `kpNormalizedIntertwiningCoefficientReduction`: the statement for the cover of Kazhdan and
  Patterson, by specializing the previous theorem to `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`.

## Sources

The argument is the analytic continuation implicit in Kazhdan and Patterson, *Metaplectic forms*,
Publ. Math. IHÉS 59 (1984), §II.1, p. 112 (source `kazhdan-patterson-1984-metaplectic-forms`,
PDF page = printed page − 33), where the factorization of the intertwining operators, obtained in
the range of convergence, is used for their continuation.
