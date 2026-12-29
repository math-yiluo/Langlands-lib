# Comparing the two expansions of the twisted defect

`twistedGerm` proves [TwistedGermStatement](TwistedGerm.md). Let $D$ be
the Levi centre and $U$ the ambient centre in `GermRows`. Write
$\Delta=I^{\mathcal E}-I$ for the defect and $s_D$ for the ordinary
Shalika projection. All eventual equalities below use `D.near` restricted
to the equisingular support of the original Levi.

## Cancelling the intermediate terms

For one intermediate Levi, `cancel_term` applies germ induction at the
prior triplet. The support inclusion `GermPairTerm.restrict` lets us
use the resulting equality of lower germs on the indicated filter.
Their common value belongs to the target fibre and hence is geometric.
The larger Levi induction hypothesis gives measured agreement of the
upper rows. `sourceStabilityLaws` converts it to equality on geometric
distributions, so the two upper rows agree at the common value.

Intersect the finitely many sets on which this argument works. The
intermediate sums agree there as distributions. Evaluate at an ambient
test $f$ and intersect with the two expansion neighbourhoods for $f$.
Subtraction gives

$$
\Delta(d,f)=\Delta(s_D d,f)+(g^{\mathcal E}-g)(d,f).
$$

## Interpolating the remaining term

`centre_support` uses the Jordan parameter and the orbit representatives
in `sourceOver_eq`, then the clopen localization theorem for a singleton.
Thus the distributions over $D$ are exactly the supported subspace at its
parameter. The ordinary Shalika laws identify this subspace with the dual
of the finite-dimensional local test quotient. `Epsilon.interpolation`
uses biduality and a linear section of the quotient map to choose a
compact Levi class $\varphi(f)$ linearly in $f$, with
$\tau(\varphi(f))=\Delta(\tau,f)$ for every distribution $\tau$ over
$D$. This identity at the centre holds for all tests.

Now let $f$ belong to the indicated test subspace. If the ambient
parameter is exceptional, `Epsilon.exceptional` and the two range
conditions give $g^{\mathcal E}(d,f)=g(d,f)=0$. Otherwise the supplied
ambient comparison gives eventual equality. Hence near $D$,

$$
\Delta(d,f)=\Delta(s_D d,f)=(s_D d)(\varphi(f))=d(\varphi(f)).
$$

The last equality uses the ordinary Shalika identity for the single test
$\varphi(f)$. The neighbourhood can depend on $f$.
