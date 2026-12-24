# Central translations on distributions over prescribed semisimple sets

These maps combine the central orbital identities in `ArchCentralQuotients`
with the support arguments of `ArchCentralSupport`. They concern the real
and complex distribution spaces of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.5.2, pp. 120–122, for the test
quotients of I.2.2–4, pp. 29–35.

Use central elements $z$ on the source and $w$ on the auxiliary group, each
aligned with the chosen full stabilizer measures. On the stable side require
coherence of the measures as well. `invariantPullback` and `stablePullback`
record the continuous test pullbacks $f(x)\mapsto f(zx)$ and
$g(y)\mapsto g(wy)$ together with their quotient formulas. Their `.map`
fields are continuous linear maps on the quotients.

`sourcePush` and `stablePush` precompose distributions with those maps.
The former sends distributions over $O$ to distributions over $zO$ and
retains finite rational orbit support. The latter sends stable distributions
over $U$ to stable distributions over $\operatorname{pr}(w)U$. Here $O,U$
are sets of points prescribing the allowed semisimple parts. The maps impose
no strong regularity condition on them. Given orbit representatives for both
sets on the stable side, `forget_push` proves compatibility with the inclusion
into auxiliary distributions by the commutation of stabilization and pullback.

`Aligned.inv` reverses transport of Haar measure by the inverse continuous
isomorphism of stabilizers. Hence the inverse central element also acts on
stable distributions. This gives a preimage for every distribution over the
translated set (`stablePush_surjective`), as the two pullbacks cancel on
representatives of test classes.
