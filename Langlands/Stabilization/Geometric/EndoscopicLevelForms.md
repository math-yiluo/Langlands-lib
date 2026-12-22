# The linear forms at an enlarged set of places in the proof of Proposition 10.3

Source: J. Arthur, *A stable trace formula I. General expansions* (2002), §10,
proof of Proposition 10.3 (pp. 137–139); §8, (8.3)–(8.9) and Corollary 8.2
(pp. 107–109); §7, (7.5), (7.6) and Lemma 7.2.

## Setting

Fix a coefficient case `A` on a finite set of places `V` (a K-group `G` with
central data, a basis `A.D` and coefficient families `A.C`), a finite set
`S ⊇ V`, an enlargement `Y : A.Enlargement S` (module `InvariantLevel`: a basis
`Y.D` on `S`, coefficient families `Y.C` on `S`, and the products `Y.P`, `Y.I`
with the bounded classes of `G^V_S`), and a test `u` on `G^V_S`. For a test `f`
on `V`, `ḟ_S = f ⊗ u` is `Y.P.tensor f u`; with `u = u^V_S` this is Arthur's
`ḟ_S = f u^V_S`.

## Definitions

* `CoefficientFamilies.auxiliaryForm c e g = Σ_{δ'} c(e, δ') g^{G̃'}(δ')`: the
  stable linear form on the auxiliary group of the proper term `e`, for
  coefficients `c` on the stable basis elements of the auxiliary groups.
* `Enlargement.invariantGap u f = I_orb(f) - I_ell(ḟ_S)`, the form
  `I_orb(f) - I_ell(f, S)`.
* `Enlargement.endoscopicGap u f = I^E_orb(f) - I^E_ell(ḟ_S)`, the form
  `I^E_orb(f) - I^E_ell(f, S)`.
* `Enlargement.stableGap u h f = S^G_orb(f) - S^G_ell(ḟ_S)` for quasisplit `G`.
  Here `S^G` is the quasisplit residual form of (7.5), (7.6).
* `Enlargement.ProductCoverage u f`: every orbital class of `Γ^E_ell(G,S,ζ)`
  whose class meets the support of `ḟ_S` is a product class `c × k`, and `ḟ_S`
  vanishes at the nonorbital elements of `Γ^E_ell(G,S,ζ)` that are not
  products and at the elements of `Δ^E_ell(G,S,ζ)` that are not products `δℓ`.
* `Enlargement.AuxiliaryPairing g gS σ c` compares the proper terms on `V` and
  on `S`. Here `σ` is injective and keeps the weights `ι(G, G')`. The stable
  elliptic form on `S` of `σ e` at `gS (σ e)` equals
  `auxiliaryForm c e (g e)`, the form `Ŝ'_ell(g e, S)`. The stable elliptic
  forms of the proper terms on `S` outside the image of `σ` vanish at their
  tests.
* `Enlargement.AuxiliaryEnlargement e e'` enlarges the auxiliary group `G̃'` of
  the proper term `e` on `V` to `S`. It consists of tests and a basis `D` for
  `G̃'` on `S`, with the central character of the auxiliary group of `e`, and
  the products `P`, `I` of the basis of `e` on `V` with the bounded elements
  `ℓ' ∈ L^E(G̃'^V_S)`. It also has a test `unit` on `G̃'^V_S` (Arthur's
  `u'^V_S`) and a bijection `transport` between the stable elements of `D` and
  those of the auxiliary basis of the proper term `e'` on `S`.
* `AuxiliaryEnlargement.lowerCoeff`: the stable elliptic coefficient of `e'` on
  `S`, carried to `D` by `transport` and extended by zero off the stable
  elements.
* `AuxiliaryEnlargement.coefficient d` is (8.7) for the auxiliary group:
  `b^{G̃'}_ell(δ', S) = Σ_{ℓ' ∈ L(G̃'^V_S)} b^{G̃'}_ell(δ'ℓ') r^{G̃'}(ℓ')`, with
  `r^{G̃'}(ℓ')` the stable unramified orbital integral of `unit`.

## Statements

`LevelFormsStatement`: for every enlargement `Y` and test `u`,

1. if `G` is quasisplit, `endoscopicGap u f = invariantGap u f` for all `f`;
2. suppose that the orbital coefficients on `V` and the elliptic coefficients on
   `S` satisfy `FormSupport`.
   * Suppose that the elliptic coefficients on `S` satisfy `EllipticInputs`,
     and that the sets `E`, `L` contain the supports of the orbital
     coefficients on `V` (`Covers`). Suppose also that `E` contains every `γ`
     with `γ × k ∈ Γ^E_ell(G,S,ζ)` for some `k`, and that `L` contains every
     `δ` with `δℓ ∈ Δ^E_ell(G,S,ζ)` for some `ℓ`. Then for every `f` with
     `ProductCoverage u f`:
     * `I_orb(f) - I_ell(f, S) = Σ_{γ ∈ E} (a^G(γ) - a^G_ell(γ, S)) f_G(γ)`;
     * `I^E_orb(f) - I^E_ell(f, S) = Σ_{γ ∈ E} (a^{G,E}(γ) - a^{G,E}_ell(γ, S)) f_G(γ)`;
     * for quasisplit `G`,
       `S^G_orb(f) - S^G_ell(f, S) = Σ_{δ ∈ L} (b^G(δ) - b^G_ell(δ, S)) f^E_G(δ)`.

     Here `a^G_ell(γ, S)`, `a^{G,E}_ell(γ, S)` and `b^G_ell(δ, S)` are the
     coefficients (8.4), (8.6), (8.7) for `u` (`Indexed.aEllS`,
     `Indexed.aEndEllS`, `Indexed.bEllS`).
   * Suppose that the proper transfers on `V` and on `S` satisfy `Matches`, that
     `g e` is a transfer of `f` for every `e`, and that `gS e'` is a transfer of
     `ḟ_S` for every `e'`. If `AuxiliaryPairing g gS σ c` holds, then (10.12):

     `(I^E_orb(f) - I^E_ell(f, S)) - ε(G) (S^G_orb(f) - S^G_ell(f, S)) = Σ_e ι(G, G'_e) (Ŝ'_orb(g e) - Ŝ'_ell(g e, S))`.

     Here `ε(G)` is `1` for quasisplit `G` and `0` otherwise,
     `Ŝ'_orb = A.C.lowerForm .orbital e` and
     `Ŝ'_ell(·, S) = A.C.auxiliaryForm c e`. This is the identity at the top of
     p. 139.

`AuxiliaryPairingStatement`: let `σ` send the proper terms on `V` injectively
to proper terms on `S` with the same weights. Let `Q e` enlarge the auxiliary
group of `e` to `S` inside the auxiliary group of `σ e`, and let `gS e'` be
transfers of `ḟ_S`. Suppose that:

* (Corollary 8.2, (8.3), for `V ⊇ V_ram(G̃')`) for every `e` and every stable
  element `x` of the basis `(Q e).D`, the value of `(g e) ⊗ u'^V_S` at `x` is
  the value of `ḟ_S` at the image of `transport x`, or `0` if there is no
  image;
* (the product hypothesis of Corollary 8.2) every stable element of `(Q e).D`
  is a product `δ'ℓ'` with `δ'` stable and `ℓ' ∈ L(G̃'^V_S)`, or else
  `(g e) ⊗ u'^V_S` vanishes there;
* (Corollary 8.2 for `V ⊉ V_ram(G̃')`) for every proper term `e'` on `S`
  outside the image of `σ`, `ḟ_S` has value `0` at the images of the stable
  elements of its auxiliary basis.

Suppose also that the elliptic coefficients on `S` satisfy `FormSupport` and
that the proper transfers on `S` satisfy `Matches`. Then `AuxiliaryPairing`
holds with `c(e, δ') = (Q e).coefficient δ'`, the coefficients
`b^{G̃'}_ell(δ', S)` of (8.7) for the auxiliary groups. In particular, the
stable elliptic form of `σ e` at `gS (σ e)` is
`Σ_{δ'} b^{G̃'}_ell(δ', S) (g e)^{G̃'}(δ')`. This is the regrouping (8.9) for
the auxiliary group, with the stable elliptic coefficients of the proper terms
on `S` as its coefficients `b^{G̃'}_ell`.

`EndoscopicLevelFormsStatement` is the conjunction of the two statements.

## Remarks

* `G'_e` runs over the proper elliptic endoscopic data unramified outside `V`.
  On `S` the proper terms are those unramified outside `S`; in Arthur's
  argument, Corollary 8.2 makes the terms ramified at a place of `S ∖ V`
  vanish. The statement takes this vanishing and the transfer identity (8.3)
  as hypotheses on the bases. It does not use the geometric content of
  Corollary 8.2, which the module `UnramifiedGroupTransfer` states.
* For quasisplit `G`, `CoefficientFamilies.endoscopicForm` is defined to be the
  invariant form (Arthur's definition of `I^E` for quasisplit `G`, (7.5)), which
  gives part 1. For other `G` it is the proper sum of (7.6).
* The statements do not fix `u = u^V_S`; Arthur's coefficients are those at the
  unit.
