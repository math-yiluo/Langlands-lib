# Independence of the stable distributions from the hyperspecial subgroups

Module `Langlands.Stabilization.Geometric.HyperspecialIndependence`. It states, for the ordinary
(untwisted) coefficients of J. Arthur, *A stable trace formula I. General expansions*, Doc. Math.
7 (2002), the property (1) of C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, Progress in Math. 317, §VI.5.2, printed p. 694, together with the remark
of Arthur after (8.1) (STF I, §8, p. 105) from which it follows. This file states both and does
not prove them. It imports the modules `Langlands.Stabilization.Geometric.GeometricForms` (the
blocks `CoefficientFamilies.invariantBlocks`) and
`Langlands.Stabilization.Geometric.UnramifiedLeviTransfer` (the structure `UnramifiedLeviSystem`
and its function `stableFunction`).

## The property in the source

Let `G` be quasisplit, without twist, let `V ⊇ V_ram` be a finite set of places and let `𝒪` be a
stable semisimple class in `G(F_V)`. For a family of hyperspecial subgroups `K_v`, `v ∉ V`,
permitted in the sense of MW VI.1.1 (printed p. 592: `K_v = G(𝔬_v)` for almost all `v`, and the
`K_v` in good position relative to a fixed minimal Levi subgroup `M_0`), MW VI.5.2 defines

`SA^G(V, 𝒪) = A^G(V, 𝒪) - Σ_{G' ∈ 𝓔(G, V), G' ≠ G} i(G, G') transfer(SA^{G'}(V, 𝒪_{G'}))`.

The distribution `A^G(V, 𝒪)` depends on the `G(F_v)`-conjugacy classes of the `K_v`, `v ∉ V`.
Property (1) says that `SA^G(V, 𝒪)` depends only on their `G_AD(F_v)`-conjugacy classes. MW use it
as an induction hypothesis, together with stability, and the remark following (1) deduces that
`SA^{G'}(V, 𝒪')` depends only on the `K_v`. In the untwisted case (`G̃ = G`, `a = 1`), MW
VI.5.5 (printed p. 697) identifies the theorems of VI.5.2 and VI.5.4 with Arthur's Global
Theorem 1′ and notes that property 5.2(1) is not stated explicitly by Arthur but is contained in
his proof. This module states it in the form that proof gives.

In the Library's framework the tests and the bases on `V` are a `DistributionBasis ζ V T`, and the
coefficients of one family are a `CoefficientFamilies D`. On a semisimple part `p : ζ.Part V`
the distribution `SA^G(V, 𝒪)` is the residual block

`(C.invariantBlocks .orbital p) - (C.properSum .orbital p)`,

the invariant distribution `A^G` minus the sum of the transfers of the stable distributions of the
proper endoscopic data. Its coordinates in the basis `D.B p` are
`C.residualCoordinates .orbital p`: these are Arthur's coefficients `b^G(δ)` before restriction
to the stable basis. The statement compares the linear forms `.val` of the residual blocks of two
families.

## Reduction used by the statement

Two permitted families `K_v` and `K'_v` coincide outside a finite set of places. Let `S` be a
large finite set containing `V` and these places. At `v ∈ S ∖ V` the two subgroups are in good
position relative to `M_0`, and by MW VI.2.2 (proof of (5), printed pp. 624–625; the statement
`HyperspecialAdjointPositionStatement` of the module
`Langlands.BruhatTits.SpecialCompact.HyperspecialAdjointPositionStatement`) the element of
`G_AD(F_v)` carrying `K_v` onto `K'_v` may be chosen to centralize `A_{M_0}`. Conjugation by it
preserves each Levi subgroup `M ⊇ M_0`, the parabolic subgroups `P ∈ 𝓟(M)`, the map `H_M` and,
by `AdjointInnerHaarStatement` of the module `Langlands.HarmonicAnalysis.AdjointInnerHaarStatement`,
the Haar measures. It therefore carries the bounded classes `k ∈ K(M^V_S)` of the first family to
those of the second, the unramified weighted orbital integrals `r^G_M(k)` to `r^G_M(k)`, and, by
transport of structure, the transfer factors `Δ_{K^V_S, M}(ℓ, k)` to `Δ_{K'^V_S, M}(ℓ, k)`.
These identities are the hypotheses on the transport `τ` below; the statement does not derive
them from the conjugation.

The comparison on `V` then uses three facts for each family:

- (8.1) (STF I, p. 105): `r^G_M(ℓ) = Σ_{k ∈ K(M^V_S)} Δ_{K^V_S, M}(ℓ, k) r^G_M(k)` for
  `ℓ ∈ L^E(M^V_S)`. Arthur remarks that this function "is easily seen to be independent of
  `K^V_S`"; the functions `s^G_M(ℓ)` of Proposition 8.1 are built from it, so they are independent
  too.
- Proposition 10.3(b), (10.11) (STF I, p. 137), with (8.7) as its term `M = G`: for `V ⊇ V_fund(G)`,
  `G` quasisplit, `S ⊇ V` large and `δ ∈ Δ(G, V, ζ)`,
  `b^G(δ) = Σ_{M ∈ 𝓛} |W^M_0| |W^G_0|⁻¹ Σ_{ℓ ∈ L^V_ell(M, S)} b^M_ell(δ_M × ℓ) s^G_M(ℓ)`.
  The coefficients `b^M_ell(δ_M × ℓ)` on `S` depend on the hyperspecial subgroups only outside
  `S`, where the families coincide, so they are the same for the two families; only `s^G_M`
  depends on the subgroups on `S ∖ V`.
- Global Theorem 1′(b) on `V`: `b^G(δ)` vanishes for `δ` outside the stable basis.

The normalization of the bases on `V` (MW VI.3.7, printed p. 664) involves the hyperspecial
subgroups, so the two families may carry different bases `D₁` and `D₂`; the statement compares them
through an identification `e` of their stable elements with the same stable distributions.

## `UnramifiedLeviSystem.withTransferred` and `UnramifiedLeviSystem.Expansion`

`X.withTransferred t` is the structure `X : UnramifiedLeviSystem` with the function `r^G_M(ℓ)` of
(8.1), the field `transferred`, replaced by `t : ∀ p, X.endo p → ℂ`. It describes the unramified
Levi data of a second family on `S ∖ V`: the other fields of `X` (the sets `L^E(M^V_S)`,
`L(M^V_S)`, the endoscopic data, the coefficients `ι_{M'}(G, G')`) do not involve the hyperspecial
subgroups.

A structure `E : X.Expansion` gives the expression (8.1) of `X.transferred` for one family: the
types `E.classes p` of bounded classes `K(M^V_S)` for each pair `p = (G, M)`, the transfer factors
`E.factor p ℓ k = Δ_{K^V_S, M}(ℓ, k)`, the integrals `E.weighted p k = r^G_M(k)`, and the identity
`E.transferred_eq : X.transferred p ℓ = ∑ᶠ k, E.factor p ℓ k * E.weighted p k`. The finite sum
`∑ᶠ` is Arthur's sum: it is zero when the support is infinite, so the identity also expresses
that only finitely many `k` contribute.

## `UnramifiedTransportStatement`

Arthur's remark after (8.1). Let `X : UnramifiedLeviSystem`, `t : ∀ p, X.endo p → ℂ`, `E` an
expansion (8.1) for `X` and `E'` an expansion (8.1) for `X.withTransferred t`. Let
`τ p : E'.classes p ≃ E.classes p` be bijections with

- `E'.factor p ℓ k = E.factor p ℓ (τ p k)`, and
- `E'.weighted p k = E.weighted p (τ p k)`.

Then `t = X.transferred`, and the functions `s^G_M` of the two systems coincide:
`(X.withTransferred t).stableFunction = X.stableFunction`.

## `HyperspecialIndependenceStatement`

Property (1) on one semisimple part. The data are:

- two bases `D₁ D₂ : DistributionBasis ζ V T` on the same tests, with coefficient families
  `C₁ : CoefficientFamilies D₁` and `C₂ : CoefficientFamilies D₂`, and a part `p : ζ.Part V`;
- a bijection `e` from the stable elements `d` of `D₁.delta p` (those with `⟨p, d⟩ ∈ D₁.Δ`) to
  those of `D₂.delta p`, with `(D₂.B p (e d)).val = (D₁.B p d).val`;
- `X`, `t`, `E`, `E'` and `τ` with the hypotheses of `UnramifiedTransportStatement`: `X` with `E`
  is the Levi data of the first family on `S ∖ V`, and `X.withTransferred t` with `E'` that of the
  second;
- a finite set `levi : Finset Λ` of Levi subgroups `M`, the weights `weight M = |W^M_0| |W^G_0|⁻¹`,
  the pairs `pairOf M = (G, M)` of `X`, and for each stable `d` of `D₁` the finite sets
  `cls d M` of classes `ℓ ∈ L^V_ell(M, S)`, as elements of `X.stable (pairOf M)`, with the
  coefficients `bS d M ℓ = b^M_ell(δ_M × ℓ)` on `S`.

The hypotheses are:

- the expansion (10.11) with (8.7) for the first family: for stable `d`,
  `C₁.residualCoordinates .orbital p d = Σ_{M ∈ levi} weight M * Σ_{ℓ ∈ cls d M} bS d M ℓ * X.stableFunction (pairOf M) ℓ`;
- the same expansion for the second family at `e d`, with the same `levi`, `weight`, `pairOf`,
  `cls` and `bS`, and with `(X.withTransferred t).stableFunction`;
- Global Theorem 1′(b) for each family: `C_i.residualCoordinates .orbital p d = 0` when `⟨p, d⟩`
  is not in `D_i.Δ`.

The conclusion is the equality of linear forms on the tests

`((C₁.invariantBlocks .orbital p) - (C₁.properSum .orbital p)).val = ((C₂.invariantBlocks .orbital p) - (C₂.properSum .orbital p)).val`.

The hypotheses (10.11), (8.7) and Global Theorem 1′(b) are the results of the induction on `V`
for each family; the statement takes them as inputs and does not derive them.

## `HyperspecialChoiceStatement`

The conjunction of `UnramifiedTransportStatement` and `HyperspecialIndependenceStatement`, with
universe parameters `u v w r` for the bases and coefficient families, `u' v' w'` for the structure
`UnramifiedLeviSystem` and `x` for the type `Λ` of Levi subgroups.
