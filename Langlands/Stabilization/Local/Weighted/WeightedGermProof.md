# Proof of the weighted germ criterion

`weightedGermLaws` proves `WeightedGermLaws` from the module
`Langlands.Stabilization.Local.Weighted.WeightedGermStatement`, for all
universe levels. That statement is the linear extraction step for the
expansions of Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.2.3 and II.2.6, together with the equisingular vanishing
step of II.2.3(1), with the local test representation of II.1.7(4) taken as a
hypothesis. All pairings are evaluations of the duals `Dist A` and `Dist B` on
tests, in the fixed measure coordinates of the module
`Langlands.Stabilization.Local.Weighted.WeightedGerm`.

The proof uses four results of the module
`Langlands.Stabilization.Local.Weighted.GermsProof` (the proof of the ordinary
Shalika laws of II.2.1–II.2.2): `geometricAt_regularNear`, which identifies the
local dual at a finite set of classes with `supportedOn`;
`shalikaProjection_represents`; `mem_nearClasses`; and `supportedOn_mono`. It
also uses `eventually_eq_of_geometricAt` of the module
`Langlands.Endoscopy.Weighted.OrbitalGermProof`.

Throughout, $C$ is a finite set of target classes, $N$ is the space
`vanishing B (regularNear B p C)` of target tests whose regular evaluations
vanish near $C$, $q$ is the quotient map by $N$, and $s$ is the linear section
of $q$ chosen in the definition of `shalikaProjection`. Since $C$ is finite,
`geometricAt_regularNear` identifies `supportedOn B p C` with the annihilator
of $N$. The five conjuncts of the statement are proved in order.

## An expansion gives locality

`WeightedExpansion.locality`: let $g$ be a top term and $f\in N$. Near the
source center, $I(\gamma)(f)=g(\gamma)(f)+P(\gamma)(f)$. The value $g(\gamma)$
lies in `supportedOn B p C`, hence in the annihilator of $N$, so
$g(\gamma)(f)=0$ and $I(\gamma)(f)=P(\gamma)(f)$. This is `WeightedLocality`
and gives one direction of the first conjunct.

## Locality makes the projection a top term

`WeightedLocality.expansion` proves the second conjunct, and with it the other
direction of the first. The range of `weightedProjection` is contained in the
range of `shalikaProjection`, which lies in the local dual by
`shalikaProjection_represents` and hence in `supportedOn B p C`. For a test
$f$, the projected difference evaluated at $f$ is, by definition of the
transposed splitting,

$$(I(\gamma)-P(\gamma))(s(q(f))).$$

The difference $s(q(f))-f$ lies in $N$, since $q(s(q(f)))=q(f)$. Applying
locality to this single test gives, near the source center,
$I(\gamma)(s(q(f))-f)=P(\gamma)(s(q(f))-f)$. Rearranging,

$$I(\gamma)(f)=(I(\gamma)-P(\gamma))(s(q(f)))+P(\gamma)(f),$$

which is the expansion equation for $f$. Each test uses its own neighborhood,
as `WeightedExpansion` allows; no neighborhood serving infinitely many tests at
once is needed.

## Uniqueness of the top germ

`WeightedExpansion.germ_eq` proves the third conjunct. Assume that the target
local test quotient `LocalTests B (regularNear B p C)` is finite-dimensional
and let $g$ be a top term. By the two previous steps the projection $g'$ is
also a top term. For each test $f$ the two expansion equations give, near the
source center, $g(\gamma)(f)+P(\gamma)(f)=g'(\gamma)(f)+P(\gamma)(f)$, so
$g(\gamma)(f)=g'(\gamma)(f)$. Both $g(\gamma)$ and $g'(\gamma)$ lie in the local
dual. The theorem `eventually_eq_of_geometricAt`, which tests on lifts of a finite
basis of the local test quotient, turns this agreement test by test into the equality
$g(\gamma)=g'(\gamma)$ on one neighborhood. Hence the germ of $g$ is
`weightedShalika`.

## Independence of the lower representatives

For the fourth conjunct, let $h_l$ and $h'_l$ be lower representatives with
$h_l=h'_l$ eventually along the source filter, for each $l$ in the finite index
type. Because the index type is finite, the finitely many neighborhoods can be
intersected (`Filter.eventually_all`): on one neighborhood $h_l(\gamma)=h'_l(\gamma)$
for every $l$. There the two values of `properLeviTerms`, which are the sums of
the $J_l(h_l(\gamma))$, agree, and so do the two values of `weightedProjection`.
Hence the two germs `weightedShalika` coincide. This step uses neither locality
nor finite-dimensionality.

## The equisingular vanishing step

`zero_expansion_of_local_test` shows that zero is a top term under the
hypotheses of the fifth conjunct. Let $D$ be the finite source center, with the
source filter $F$ finer than `nearClasses A q D`, and let $g_0$ be a
representative of the ordinary germ at $D$ with $P=I\circ g_0$ eventually along
$F$. The range condition for the zero map is trivial. Fix a target test $f$ and,
by the local representation hypothesis (II.1.7(4)), a source test $f'$ with
$I(\gamma)(f)=\gamma(f')$ for $\gamma$ near $D$. By `mem_nearClasses` there is a
neighborhood $U$ of $D$ on all of whose `supportedOn A q U` this formula holds.
The value $g_0(\gamma)$ lies in the local dual at $D$, which is
`supportedOn A q D` by `geometricAt_regularNear`, and so in
`supportedOn A q U` by `supportedOn_mono`, because $U$ contains $D$. Hence the
formula applies to $g_0(\gamma)$ itself. Combining it with the testwise equation
$g_0(\gamma)(f')=\gamma(f')$ of the ordinary germ and with the hypothesis on the
proper terms, one gets along $F$

$$P(\gamma)(f)=I(g_0(\gamma))(f)=g_0(\gamma)(f')=\gamma(f')=I(\gamma)(f),$$

which is the expansion equation with top term $0$. Under the finite-dimensionality
hypothesis of the fifth conjunct, the uniqueness step applied to the zero top
term identifies `weightedShalika` with the germ of $0$, which is $0$.
