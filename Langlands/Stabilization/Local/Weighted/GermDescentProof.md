# Independence of the maximal term from the decomposition

The theorem `germDescentLaws` proves `GermDescentLaws` (module `GermDescentStatement`). It implements the cancellation of the proper terms in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.6(5)–(7). We use the notation of that statement: for a tuple $\delta$ of distributions on the target test quotients,

$$\tau(\delta)=\sum_i T_i^*(\delta_i),\qquad v(\delta)=\sum_i h_i(\delta_i),$$

where $T_i$ is the test transfer of `E i` and $h_i$ is the maximal term of the $i$-th component expansion. The proof first works with the image filter $\tau_* H$ and then passes to $F$ through the hypothesis $F\le\tau_* H$.

**Splitting the integral.** Each $h_i$ takes values supported on the output classes, so $v(\delta)$ does too, being a finite sum. Fix a test $f$. Each component expansion holds on a set in $K_i$; pulling it back along the coordinate projection $\delta\mapsto\delta_i$, which tends to $K_i$ along $H$, and intersecting these finitely many sets with the sets in $H$ where the two sum identities for $I$ and $P$ hold gives, on a set in $H$,

$$ I(\tau(\delta))(f)=v(\delta)(f)+P(\tau(\delta))(f). $$

**The expansion.** By `geometricAt_regularNear`, a distribution supported on the output classes annihilates every test that vanishes near these classes. Hence $I-P$ kills such tests eventually along $\tau_*H$, which is `WeightedLocality` on $\tau_* H$. The projection theorem `WeightedLocality.expansion` shows that the projected representative $g$ (`weightedProjection`) is a maximal term there. Its support condition does not depend on the filter, and each eventual identity transfers from $\tau_*H$ to $F$ by $F\le\tau_*H$. This gives the first conclusion, the expansion on $F$.

**Comparison with the sum.** Assume now that the local test quotient at the output classes is finite-dimensional. For each test $f$, comparing the identity above with the expansion of $g$ along $\tau_* H$ cancels the proper term, so $v(\delta)(f)=g(\tau(\delta))(f)$ on a set in $H$. Both $v$ and $g\circ\tau$ take values supported on the output classes. Finite-dimensionality therefore makes these test-by-test equalities hold simultaneously on one set in $H$, by `eventually_eq_of_geometricAt`. This proves $v=g\circ\tau$ eventually along $H$.

**Remaining conclusions.** On the set $S=\{\delta : v(\delta)=g(\tau(\delta))\}$, which lies in $H$, two tuples with the same image under $\tau$ have the same value of $v$. Uniqueness of the germ on $F$ follows from `WeightedExpansion.germ_eq`: every maximal term on $F$ has the germ `weightedShalika`, which is the germ of $g$. Finally, if every $h_i$ vanishes eventually along $K_i$, then all $h_i(\delta_i)$ vanish on a set in $H$, so $v$ and hence $g\circ\tau$ vanish there. Thus $g$ vanishes on a set in $\tau_*H$, hence on a set in $F$, and the germ `weightedShalika` on $F$ is zero.
