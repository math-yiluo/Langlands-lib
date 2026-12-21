# The elliptic expansions on a large set of places

Module `Langlands.Stabilization.Geometric.UnramifiedEllipticExpansion`.

## Setting

The notation is that of the module `Langlands.Stabilization.Geometric.UnramifiedEllipticCoefficients`.
`V ⊆ S` are finite sets of places with bases `DV`, `DS`. `P : UnramifiedProduct DV DS` carries the
bounded classes `k ∈ K(G^V_S)`, the tests `P.tests` on `G^V_S` and the product of tests
`P.tensor f u`. `I : P.Indexed` gives the single-index products `I.product e k ∈ DS.Γ` and
`I.productE d ℓ ∈ DS.ΔE`. `C : CoefficientFamilies DS` gives the coefficients `C.aEndEll`
(Arthur's `a^{G,E}_ell` for `S`), `C.bEll h` (his `b^G_ell` for `S`, `G` quasisplit) and the sets
`C.ΓEell = Γ^E_ell(G,S,ζ)`, `C.ΔEell = Δ^E_ell(G,S,ζ)`. For `f` a test for `V` and `u` a test on
`G^V_S`, `ḟ_S = P.tensor f u` is a test for `S`. Arthur's case is `u = u^V_S`, the unit of the
unramified Hecke algebra.

## Definitions

- `Indexed.ellipticPreimage I C`: the `e ∈ DV.Γ` with `I.product e k ∈ C.ΓEell` for some `k`.
- `Indexed.stablePreimage I C`: the `d ∈ DV.ΔE` with `I.productE d ℓ ∈ C.ΔEell` for some `ℓ`.

Arthur notes that the preimage of `Γ_ell(G,S,ζ)` under `γ ↦ γk` is contained in `Γ_ell(G,V,ζ)`
(STF I, p. 31). In the same way, these sets stand for subsets of Arthur's index sets
`Γ^E_ell(G,V,ζ)` and `Δ^E_ell(G,V,ζ)` in (8.8) and (8.9).

## `EndoscopicEllipticRegroupingStatement` ((8.8))

For all `I`, `C`, assume

- (a) `C.aEndEll e ≠ 0 → e ∈ C.ΓEell`. This is a support property of the coefficient family
  for `S` alone: Arthur's `a^{G,E}_ell` is defined on `Γ^E_ell(G,S,ζ)`.

Then the statement first asserts: `I.aEndEllS C u e ≠ 0` implies `e ∈ ellipticPreimage`, for
every `u`. Next, for every `u` and `f`, assume:

- (b) Orbital coverage. Every orbital class `c'` of `G^Z_S` (an element of `ζ.OrbitalClass S`) with
  `DS.orbital c' ∈ C.ΓEell` whose underlying set meets the support `TS.support ḟ_S` is a product
  class `P.productClass c k`. For `u = u^V_S` this is a property of conjugacy classes that has to
  be proved; the Library does not prove it. The expected argument: the support of `ḟ_S` consists
  of points whose component on `S \ V` lies in the support `K^V_S Z^V_S` of `u^V_S`, so a class
  meeting it has a bounded component on `S \ V`. Together with the triviality of `ζ^V_S` on
  central stabilizers (`UnramifiedProduct.stabilizer`), this should make it a product class
  `c × k`.
- (c) Nonorbital coverage. Every element of `C.ΓEell` outside the range of `DS.orbital` that is
  not a product `I.product e k` vanishes at `ḟ_S`. This is a condition on the choice of the
  bases, of the same kind as the existence of `I`. It holds when the basis for `S` is the product
  of the basis for `V` with a basis for `G^V_S`. Indeed, by `stabilizer` every element of the
  basis for `G^V_S` is orbital. So a nonorbital element for `S` has the form `e × σ^V_S(c)` with
  `e` nonorbital. It is a product `e × k` when the class `c` is bounded, and it vanishes at
  `f ⊗ u^V_S` otherwise.
- (d) Finiteness. The set of `e' ∈ C.ΓEell` with `C.aEndEll e' · ḟ_{S,G}(e') ≠ 0` is finite, where
  `ḟ_{S,G}(e') = DS.invariant e' ḟ_S`. For `ḟ_S ∈ H_adm(G,S,ζ)` Arthur treats the expansion of
  `I^E_ell(ḟ_S)` in Lemma 7.2 as a finite sum.

Then, for every set `E ⊆ DV.Γ` that contains `ellipticPreimage`,

`Σ_{e' ∈ Γ^E_ell(G,S,ζ)} a^{G,E}_ell(e') ḟ_{S,G}(e') = Σ_{e ∈ E} a^{G,E}_ell(e, S) f_G(e)`,

where `a^{G,E}_ell(e, S)` is `I.aEndEllS C u e` ((8.6)) and `f_G(e)` is `DV.invariant e f`. All
sums are `∑ᶠ`.

## `StableEllipticRegroupingStatement` ((8.9))

For all `I`, `C` and `h : G.toMultipleGroup.IsQuasiSplit`, assume

- (a) `C.bEll h d ≠ 0 → d ∈ C.ΔEell`, a support property of the coefficient family for `S`.

Then the statement first asserts: `I.bEllS C h u d ≠ 0` implies `d ∈ stablePreimage`, for every
`u`. Next, for every `u` and `f`, assume:

- (b) Coverage. Every element of `C.ΔEell` that is not a product `I.productE d ℓ` vanishes at
  `ḟ_S`, that is, `DS.endoscopic d' ḟ_S = 0`. This has two sources. The first is a condition on
  the choice of the bases: the extended basis for `S` should be the product of the extended
  basis for `V` with that of `G^V_S`. The second has to be proved, and the Library does not prove
  it. An element `δ^V` of the
  extended basis of `G^V_S` comes from a stable element `δ'` on an endoscopic group `G'`, and
  `u^V_S` takes at `δ^V` the value at `δ'` of the transfer of `u^V_S` to `G'`. By the fundamental
  lemma for the unit (STF I, Corollary 8.2, at the places `S \ V`), this transfer is the unit of
  `G'`, whose stable orbital integrals vanish unless `δ'` is bounded, that is, unless
  `δ^V = σ^V_S(ℓ)` with `ℓ ∈ L^E(G^V_S)`.
- (c) Finiteness. The set of `d' ∈ C.ΔEell` with `C.bEll h d' · ḟ^E_{S,G}(d') ≠ 0` is finite.

Then, for every set `D ⊆ DV.ΔE` that contains `stablePreimage`,

`Σ_{d' ∈ Δ^E_ell(G,S,ζ)} b^G_ell(d') ḟ^E_{S,G}(d') = Σ_{d ∈ D} b^G_ell(d, S) f^E_G(d)`,

where `b^G_ell(d, S)` is `I.bEllS C h u d` ((8.7)) and `f^E_G(d)` is `DV.endoscopic d f`.

## `EllipticExpansionRegroupingStatement`

The conjunction of the two statements above.

## Relation to Arthur's (8.8) and (8.9)

Arthur obtains (8.8) and (8.9) in two steps (STF I, p. 109). First, for `V ⊇ V_fund(G)` and `S`
large enough that `ḟ_S = f u^V_S ∈ H_adm(G,S,ζ)`, Corollary 8.2 and the definition (7.5) give
`I^E_ell(f, S) = I^E_ell(ḟ_S)` and `S^G_ell(f, S) = S^G_ell(ḟ_S)`. Second, the expansions of
`I^E_ell(ḟ_S)` and `S^G_ell(ḟ_S)` from Lemma 7.2 are regrouped. The two statements are the second
step, with the left sides written as these expansions. The first step and Lemma 7.2 are not part
of this module. Arthur takes `E = Γ^E_ell(G,V,ζ)` and `D = Δ^E_ell(G,V,ζ)`. The first
conjunct of each statement shows that the coefficients vanish off the preimages, so any such
superset gives the same sum.

## Source

J. Arthur, *A stable trace formula I. General expansions*, J. Inst. Math. Jussieu 1 (2002):

- §8, pp. 109–110: the identities `I^E_ell(f,S) = I^E_ell(ḟ_S)`, `S^G_ell(f,S) = S^G_ell(ḟ_S)`, and
  (8.8), (8.9), concluded from the expansions in Lemma 7.2.
- §8, pp. 108–109: (8.6), (8.7) and the products `γk`, `δℓ`.
- §2, p. 31: the preimage of `Γ_ell(G,S,ζ)` under `γ ↦ γk` lies in `Γ_ell(G,V,ζ)`.
