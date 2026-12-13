# Central projections on derived Zuckerman values

`ZuckermanCentralSplitStatement` concerns a theta-stable parabolic of a group of inner type. Let $W_0$ embed in $W$ and let $C_0,C$ represent their coinductions. Suppose $C_0$ has infinitesimal character $\chi$ and `CoinductionCenterLowers` holds from the whole space of $W$ to the image of $W_0$ at $\chi$. Take any witnessed degree-$n$ derived Zuckerman values $H_0,H$ for $C_0,C$.

There are pair intertwiners $a:H_0\to H$ and $b:H\to H_0$ with $ba=1$ and $ab$ equal to the action of a central element $z$ with $\chi(z)=1$. The image of $a$ consists exactly of those vectors killed, for each central element $t$, by some power of $t-\chi(t)$. The exponent may depend on the vector and on $t$.

This is the derived step in the infinitesimal-character projection argument of Mœglin–Waldspurger I.7. `thetaParabolicCoinductionSplit` first gives the corresponding splitting on $C_0,C$. For `zuckerman_lifts_center`, central action on both complexes of a derived presentation gives comparison maps by inner type and naturality of the enveloping action. This naturality also gives compatibility with the counits and with the projection on cycles, using the inclusion of the kernel module. `zuckerman_central_split` lifts the two intertwiners and uses `DerivedPresentation.Lifts.unique` to identify their composites with the identity and the central action.

By `zuckermanInfinitesimalCharacter`, the image of $a$ already has scalar character $\chi$. Conversely, the projection $T=ab$ is idempotent. If $(T-1)^m x=0$, induction gives $Tx=x$ since $T$ kills $(T-1)x$. Applying this at $z$ puts every generalized character vector in the image. No concentration in a single degree is needed for this implication.
