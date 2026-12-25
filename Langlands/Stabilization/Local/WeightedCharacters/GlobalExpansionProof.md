# Proof of the global Levi expansion

`globalExpansion` proves `GlobalExpansionStatement`, the reordering in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.9 (3)–(5), p. 1202.

**Linearity.** For each ambient translate `j`, `globalStable` (the proof of
`GlobalStableStatement`) applied to `D.G j` under `D.Converges` shows that
`(D.G j).stable B d μ` is linear. Precomposing with the linear transfer
`D.transfer j` and taking the finite sum `CentreTranslates.sum` with the
constant coefficients $i_{M'}(\tilde G,G'(s))$ gives the linearity of
`endoscopic`.

**Integrability.** Fix $l$ and $z$. Distributing the stable weight
`B.weight d l z` over the finite sum `mid` writes `term l z f` as the sum,
over the ambient translates `j` in `upper l z`, of the stable integrand
`(D.G j).term B d l z (D.transfer j f)` multiplied by the constant
$i_{L'}(\tilde G,G'(s))$. For `j` in `upper l z` the datum `z` lies in the
lifts of `D.G j` at `l`, so `D.Converges` makes that integrand integrable;
a finite sum of constant multiples of integrable functions is integrable.

**The identity.** After unfolding `endoscopic` and `StableLevis.stable`, the
coefficient of each ambient translate is moved inside its double sum and the
sums over `j` and $l$ are exchanged. The private lemma `sum_incidence`
exchanges, for fixed $l$, the sum over `j` of the sums over the lifts of
`D.G j` with the sum over all `z` of the sums over the `j` whose lifts
contain `z`; it rewrites the incidence condition by `Finset.sum_filter` as an
indicator on the finite product. The set of such `j` is `upper l z` by
definition. Each integral of `term l z f` is then split over that finite sum
by `integral_finsetSum`, and the constants are taken out of the integrals.

The remaining scalar identity is
$i_{M'}(\tilde G,G'(s)) = i_{M'}(\hat L,\hat L')\, i_{L'}(\tilde G,G'(s))$,
the private lemma `weight_factor`: for elliptic data $D,E,F$,
`D.weight F = E.weight F * D.weight E`. Since every `Elliptic` datum is
elliptic, `Elliptic.weight` is the rational number
`barredCentreOrder F.D / barredCentreOrder D.D` cast to ℂ (the definition of
`Coefficient.iLevi`), and the identity is the cancellation of the nonzero
barred centre order of $E$ in a product of two such ratios.
