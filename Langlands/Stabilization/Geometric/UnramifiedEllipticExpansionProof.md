# Proof of the regrouping of the elliptic expansions

The module `Langlands.Stabilization.Geometric.UnramifiedEllipticExpansionProof` proves
`EllipticExpansionRegroupingStatement` from `Langlands.Stabilization.Geometric.UnramifiedEllipticExpansion`
as the theorem `ellipticExpansionRegrouping`. The proof collects terms separately in the two expansions.

- `endoscopicEllipticRegrouping` rewrites the expansion of `I^E_ell(ḟ_S)` over
  `Γ^E_ell(G,S,ζ)` as the right side of (8.8).
- `stableEllipticRegrouping` does the same for `S^G_ell(ḟ_S)` and (8.9) when `G` is quasisplit.

Here `ḟ_S = P.tensor f u`. The source is J. Arthur, *A stable trace formula I. General
expansions* (2002), §8, pp. 109–110. There Arthur substitutes the definitions (8.4), (8.6) and (8.7)
of the coefficients for `S` into the expansions over the basis for `S` and collects terms.
The module carries out that collection for finite sums (`finsum`).

## Auxiliary lemmas on finite sums

All sums take values in `ℂ`.

- By `finsum_mem_eq_finsum_of_support_subset`, if the support of `f` lies in `s`, then
  `Σᶠ_{i∈s} f(i) = Σᶠ_i f(i)`.
- By `finsum_mem_superset`, if the support of `F` lies in `s` and `s ⊆ t`, then
  `Σᶠ_{i∈s} F(i) = Σᶠ_{i∈t} F(i)`.
- Let `c` vanish off `s`, and suppose `Σᶠ_{b∈K} c(φ(a,b)) y(b) ≠ 0`.
  Then `exists_mem_of_finsum_ne_zero` gives `φ(a,b) ∈ s` for some `b`, since otherwise every term is zero.
- The key lemma `finsum_regroup_products` takes a map `φ : A → B → Γ` with
  `(a,b) ↦ φ(a,b)` injective, a set `s ⊆ Γ` and functions `c, w : Γ → ℂ`, `x : A → ℂ`, `y : B → ℂ`.
  It uses four hypotheses.
  1. `c` vanishes off `s`.
  2. `w` vanishes at every element of `s` outside the range of `φ`.
  3. `w(φ(a,b)) = x(a) y(b)`.
  4. Only finitely many `g ∈ s` satisfy `c(g) w(g) ≠ 0`.

  It concludes

  `Σᶠ_{g∈s} c(g) w(g) = Σᶠ_{a ∈ {a | ∃ b, φ(a,b) ∈ s}} (Σᶠ_{b ∈ {b | ∃ a', φ(a',b) ∈ s}} c(φ(a,b)) y(b)) · x(a)`.

  The proof has four steps. By (1), the support of `T = c·w` lies in `s`, and by (2) also in the
  range of `φ`. So the left side equals the unrestricted sum `Σᶠ_g T(g)`, which equals the sum
  over the range of `φ`. Injectivity turns this into `Σᶠ_{(a,b) ∈ A×B} T(φ(a,b))`. Mathlib's
  `finsum_mem_range` does this step, and finiteness of the support carries over by injectivity.
  Next, `finsum_curry` writes the double sum as an iterated sum, using the finiteness in (4). Each
  term is `c(φ(a,b)) x(a) y(b)` by (3). Finally, `finsum_mul` pulls `x(a)` out of the inner sum. The
  outer and inner sums may be restricted to the two index sets of the statement because the
  summands vanish off them, by (1).

## The endoscopic case (8.8)

Take `φ = I.product` (the products `γk` as single basis elements, injective by
`I.product_injective`) and `s = Γ^E_ell(G,S,ζ)` (`C.ΓEell`). Take `c = a^{G,E}_ell` (`C.aEndEll`),
`w(γ') = ḟ_{S,G}(γ')`, `x(γ) = f_G(γ)` and `y(k) = r^G(k)` (`P.unramifiedOrbital u k`). The inner
sum in `finsum_regroup_products` is then the definition (8.6) of `a^{G,E}_ell(γ, S)`
(`I.aEndEllS C u γ`), and the outer index set is `ellipticPreimage`.

- The support claim `a^{G,E}_ell(γ, S) ≠ 0 → γ ∈ ellipticPreimage` is
  `exists_mem_of_finsum_ne_zero`.
- Hypothesis (3), `ḟ_{S,G}(γk) = f_G(γ) r^G(k)`, comes from `P.pair_apply`. By `I.pair_eq`,
  `P.pair γ k` is the single basis element `γk` with coefficient one.
- Hypothesis (2), vanishing at elements of `Γ^E_ell(G,S,ζ)` that are not products, splits into two
  cases. Take first an orbital class `c'` whose class does not meet the support of `ḟ_S`. Then
  `ḟ_{S,G}(c') = 0` by `DS.orbitalSupport`. An orbital class that meets the support is a product
  class `c × k` by the orbital coverage hypothesis. Its basis vector is the product
  `I.product (DV.orbital c) k`, by `P.pair_orbital` and `I.pair_eq`. This contradicts the
  assumption that it is not a product. A nonorbital element that is not a product vanishes by the
  nonorbital coverage hypothesis.
- Hypothesis (4) is the statement's finiteness hypothesis.

Last, `finsum_mem_superset` replaces `ellipticPreimage` by any set `E` containing it, because
`γ ↦ a^{G,E}_ell(γ, S) f_G(γ)` vanishes off `ellipticPreimage`.

## The stable case (8.9)

The argument is the same with `φ = I.productE` (injective by `I.productE_injective`) and
`s = Δ^E_ell(G,S,ζ)` (`C.ΔEell`). Take `c = b^G_ell` (`C.bEll h`), `w(δ') = ḟ^E_{S,G}(δ')`,
`x(δ) = f^E_G(δ)` and `y(ℓ) = r^G(ℓ)` (`I.stableUnramifiedOrbital u ℓ`). Hypothesis (3) is
`I.productE_apply`, and hypothesis (2) is the statement's coverage hypothesis. The inner sum is
the definition (8.7) of `b^G_ell(δ, S)` (`I.bEllS C h u δ`).
