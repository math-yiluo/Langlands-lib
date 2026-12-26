# Cancellation of the intermediate terms in the twisted germ

`Twisted.TwistedGermStatement` gives a local deduction of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.4.4(2)–(3), pp. 975–977. The weighted expansions are those
of vol. 1, II.2.3, pp. 262–263, and II.2.6, pp. 267–268, in the
coordinates of `Weighted.GermCentre`. The orbital tests use the source
discriminants and neutral centralizer measures. Weighted agreement on
the larger Levis uses the measure factors of `Weighted.MeasuredAgreement`.

Fix compatible stable semisimple centres $D$ on the twisted Levi and
$U$ on the ambient space. Put $\Delta=I^{\mathcal E}-I$ for the two
weighted forms of `ComparisonInputs`, and write $s_D$ for the ordinary
Shalika projection. All germ assertions below are on the equisingular
support near $D$.

`GermRows` assumes the ordinary and endoscopic expansions. Each
intermediate term specifies a larger Levi with its weighted comparison
data and an earlier triplet with the two lower germs, as in
`Weighted.GermPairTerm`. The induction hypotheses are the comparisons
of II.1.16(i) and II.2.7 on the selected domains. The former applies to
the larger Levi and the latter to the earlier triplet. The intermediate
sums then agree as distributions near $D$. For each ambient test $f$,

$$
\Delta(d,f)=\Delta(s_D d,f)+(g^{\mathcal E}-g)(d,f)
$$

near $D$, where $g^{\mathcal E}$ and $g$ are the two ambient germs.
The neighbourhood in this equation can depend on $f$.

The ambient comparison away from the exceptional set, used in VIII.4.4
from III.8.5, is an explicit input. At exceptional parameters the test
subspace of `TwistedExceptional` kills the two supported terms separately.
There is a complex-linear map $\phi$ to compact Levi classes satisfying
$\tau(\phi f)=\Delta(\tau,f)$ for all $f$ and every geometric distribution
$\tau$ over $D$. For $f$ in the indicated test subspace one has

$$
\Delta(d,f)=\Delta(s_D d,f)=d(\phi f)
$$

near $D$. This is local interpolation. The comparison of the two
weighted forms at the original Levi is not assumed.
