# Proof of the reductions at the center

`germComparisonLaws` proves `GermComparisonLaws` from the module `GermComparisonStatement`: the linear deductions in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.8–10, pp. 271–274. The filter `nearIn` restricts each expansion to the comparison set $D$. The proof uses `geometricAt_regularNear` from the module `GermsProof`, `eventually_stable_germ` from the module `StableGermProof` and `eventually_eq_of_geometricAt` from the module `Langlands.Endoscopy.Weighted.OrbitalGermProof`.

Since $C$ and $U$ are finite, `geometricAt_regularNear` identifies the local dual at each center with the distributions supported there. Hence $u_0(\gamma)$ is supported on $C$ for every $\gamma$, and the values of the top terms $g$ and $g'$ lie in the local dual of the target at $U$.

## Lifts

`HasGermLifts.exists_of_eventually` lets one choose a lift of a fixed distribution at the center satisfying any property holding eventually on `nearIn`. The theorems `regular_germ_lifts` and `stable_regular_germ_lifts` show how the lifting hypothesis is obtained when $D$ is a span of regular evaluations. The first takes $D$ to be the span over a detecting regular locus and obtains lifts of all distributions supported on $C$ from `ordinaryShalikaLaws`. The second takes $D$ to be the span of stable rows over an open dense row-saturated locus and obtains lifts of the stable distributions supported on $C$ from `stableGermLaws`. Neither theorem is used in the proof of `germComparisonLaws`.

## Equality

Cancel the equal intermediate sums in the two expansions, using equality of the integrals on $D$. For each test $f$, eventually

$$g(\gamma)(f)+I(u_0(\gamma))(f)=g'(\gamma)(f)+I'(u_0(\gamma))(f).$$

If equality of integrals holds at the center, the terms involving $u_0$ cancel, since $u_0(\gamma)$ is supported on $C$. Both top terms lie in the target local dual. `eventually_eq_of_geometricAt` uses finite-dimensionality of the target local test space to pass from agreement for each test to equality of the germs. Conversely, given eventual equality of the germs, lift each $\tau$ at the center sufficiently near for this identity and that equality to hold. Cancel the top terms to obtain equality on $\tau$ for the chosen test.

## Stability

For each test $f$ in the kernel $K$ of the target stable rows, stability of $I$ on $D$ and eventual stability of the intermediate sum give

$$g(\delta)(f)+I(u_0(\delta))(f)=0$$

eventually. Suppose $I$ is stable at the center. By `eventually_stable_germ`, which uses finite-dimensionality of the source local test space, $u_0$ eventually maps stable distributions to stable ones. Since $D$ consists of stable distributions, $u_0(\delta)$ is then stable and supported on $C$, so the second term vanishes. `eventually_kills_subspace` chooses tests in $K$ whose images form a basis of the image of $K$ in the finite-dimensional target local test quotient, intersects the resulting neighborhoods and shows that $g(\delta)$ kills all of $K$ on a single neighborhood. For the converse, lift each stable $\tau$ supported on $C$ sufficiently near that $g(\delta)$ kills $K$ and the displayed identity holds for $f$. Then $I(\tau)(f)=0$.

## Vanishing

Two eventually vanishing top germs are eventually equal, and an eventually vanishing germ is eventually stable. Applying the reverse implications proves the stated consequences of vanishing.
