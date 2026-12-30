# Proofs for the linear forms at an enlarged set of places

This module proves `LevelFormsStatement` as `levelForms`, `AuxiliaryPairingStatement` as
`auxiliaryPairing`, and their conjunction `EndoscopicLevelFormsStatement` as
`endoscopicLevelForms`. They are the opening of the proof of Proposition 10.3
in J. Arthur, *A stable trace formula I. General expansions* (2002), §10,
pp. 137–139.

The proof uses three earlier results. The first is `geometricExpansion`, the
geometric expansions of Lemma 7.2 with their coefficient criteria. The second
is `properExpansion`, whose finiteness of the lower terms is used. The third is
the module `UnramifiedEllipticExpansionProof`, which supplies the regroupings
(8.8) and (8.9) (`endoscopicEllipticRegrouping`, `stableEllipticRegrouping`)
and the general regrouping of a sum over products (`finsum_regroup_products`).

## Two finite-sum lemmas

* By `finsum_mem_sub_of_finite`, `Σ_{i ∈ s} (f i − g i)` is
  `Σ_{i ∈ s} f i − Σ_{i ∈ s} g i` when `f` and `g` have finite support on `s`.
  The whole index set need not be finite.
* Suppose `φ(a, b)` is injective in the pair `(a, b)` and `t(φ(a, b)) = t₀(a) r(b)`.
  If `c · t` has finite support, `support_regrouped_finite` shows that
  `a ↦ (Σ_{b ∈ s} c(φ(a, b)) r(b)) t₀(a)` has finite support. A nonzero value at
  `a` gives some `b` with `c(φ(a, b)) t(φ(a, b)) ≠ 0`. Since `φ` is injective,
  the pairs `(a, b)` of this kind form a finite set.

## Supports of the elliptic coefficients

The two support lemmas assume `CoefficientFamilies.EllipticInputs` for `C`.

* For quasisplit `G`, `bEll_mem` shows that `b_ell(δ) ≠ 0` implies `δ ∈ C.ΔEell`. The residual coordinates
  are the coordinates of the invariant elliptic distribution minus those of the
  proper sum. So a nonzero coordinate comes from one of two sources. One is an
  elliptic `γ` whose inverse coefficient at `δ` is nonzero. The other is a lower
  elliptic pair whose image is `δ`.
* `aEndEll_mem` shows that `a^E_ell(γ) ≠ 0` implies `γ ∈ C.ΓEell`. The distribution `endoVector` with
  coordinates `C.endoscopicCoordinates .elliptic` is the proper sum, plus the
  residual when `G` is quasisplit (`endoVector_eq`). So a nonzero coordinate at
  `γ` gives an element of `C.ΔEell` whose transfer row is nonzero at `γ`.

## The gap expansions

Fix an enlargement `Y` from `V` to `S` and an unramified test `u` on `S − V`.
The gaps are the forms on `V` minus the elliptic forms on `S` evaluated at
`f ⊗ u`.

* When `G` is quasisplit, the endoscopic forms are the invariant forms by (7.5).
  Thus the two gaps agree by definition (`endoscopicGap_eq_invariantGap`).
* `invariantGap_expansion` (the invariant expansion). Lemma 7.2 for the orbital
  forms on `V` gives `I_orb(f) = Σ_{γ ∈ E} a^G(γ) f_G(γ)`. Lemma 7.2 for the
  elliptic forms on `S` gives `I_ell(f ⊗ u, S)` as a sum over `C.ΓEell`. Each
  product value factors as `f_G(γ) u(k)`. By the coverage hypothesis
  `ProductCoverage`, every element of `C.ΓEell` that is not a product has
  value `0` at `f ⊗ u`. An orbital element either has its class disjoint from
  the support of the test or is the image of a product class, and the other
  elements are covered directly. `finsum_regroup_products`
  then rewrites the elliptic sum as
  `Σ_{γ ∈ E} a^G_ell(γ, S) f_G(γ)`. The inner sums over the classes `k` are
  identified with the coefficient `aEllS` of (8.4). The outer sum may be taken
  over `E` because it contains the elliptic preimage. `support_regrouped_finite`
  shows that this sum has finite support, so `finsum_mem_sub_of_finite`
  combines the two expansions into one sum over `E`.
* `gap_expansions` (the endoscopic and stable expansions). The steps are the
  same. The regroupings of the elliptic sums now come from
  `endoscopicEllipticRegrouping` (8.8), with the coefficients `aEndEllS` (8.6),
  and from `stableEllipticRegrouping` (8.9) for quasisplit `G`, with the
  coefficients `bEllS` (8.7). The support lemmas `aEndEll_mem` and `bEll_mem`
  supply their hypotheses.
* `gap_auxiliary` ((10.12)). Lemma 7.2 for the proper parts gives the
  endoscopic form on `V` and the endoscopic elliptic form on `S`. Each is the
  stable form, if `G` is quasisplit, plus the weighted sum of the lower forms of
  the proper terms at matching tests. Under `AuxiliaryPairing`, `σ` is injective
  and preserves weights. The lower form of `σ(e)` at its test is the auxiliary
  form of `e` at `g(e)`, and the lower forms of terms outside the range of `σ`
  vanish. So the weighted lower sum on `S` is the weighted auxiliary sum on
  `V`. Subtracting gives the endoscopic gap minus the stable gap (or minus `0`)
  as `Σ_e ι(e) (lowerForm(g(e)) − auxiliaryForm(g(e)))`.

## The auxiliary pairing

`lowerForm_eq_auxiliary` is the smaller (8.9) for one proper term. Let `Q` be an
`AuxiliaryEnlargement` of the term `e` on `V` to the term `e'` on `S`. Assume
that the test `g'` of `e'` has the same stable values on the stable basis as
`g₀ ⊗ u'` on `Q.D.Δ` through `Q.transport`. Assume also that every element of
`Q.D.Δ` with nonzero value at `g₀ ⊗ u'` is a product `d × ℓ` of a stable
element and a stable class. Then the lower form of `e'` at `g'` equals
`Σ_{d} Q.coefficient(d) · g₀(d)`, the auxiliary form. The proof moves the lower
sum to `Q.D.Δ` along `Q.transport`, where its terms are
`lowerCoeff(x) · W(x)` with `W(x)` the value at `g₀ ⊗ u'`. It then regroups
with `finsum_regroup_products` for `productE`. A product with a nonzero term has
a stable first factor and a stable class as second factor, because `productE`
is injective. So the outer sum runs over the stable basis and the inner sum
over the stable classes, and this is the coefficient (8.7) of the auxiliary
group.

`auxiliaryPairing_of` proves `AuxiliaryPairing` for the coefficients
`Q(e).coefficient`. Proper matching on `S` turns the stable values of the
matching test `gS(e')` into the values of `f ⊗ u` at the images. The transfer
hypothesis then gives the stable-value hypothesis of
`lowerForm_eq_auxiliary` for `e' = σ(e)`, and `properExpansion` gives the
finiteness of the lower terms. For `e'` outside the range of `σ`, every image
value is `0` by hypothesis, so every lower term and the lower form vanish.

## The theorems

`levelForms` assembles `endoscopicGap_eq_invariantGap`,
`invariantGap_expansion`, `gap_expansions` and `gap_auxiliary`.
`auxiliaryPairing` is `auxiliaryPairing_of`, and `endoscopicLevelForms` is
the pair of the two.
