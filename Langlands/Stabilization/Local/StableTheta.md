# Recursive subtraction for the stable compact maps

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.2.2(1), p. 957 and VIII.2.5, p. 960, the ambient space is
quasi-split with inner twist. Fix the bottom Levi and trivialize the measure
lines compatibly. The two constructions have the same subtraction law.
With ordinary classes $A_G$, stable classes $B_G$, projection $p_G$ and
transfer $T_s:A_G\to B_{G'(s)}$, the equation for stable maps is

$$
F_G(p_Gx)=b_G(x)-\sum_{s\ne1} i_{\tilde M}(\tilde G,\tilde G'(s))
 F_{G'(s)}(T_s x).
$$

* For `stableTheta`, $b_G=p^{st}_{\tilde M}\circ{}^c\theta^G_{\tilde M}$
  takes values in the stable almost compact quotient of the Levi.
* For `stableIntegral`, $b_G={}^cI^G_{\tilde M}(\delta,\cdot)$ takes complex
  values for a fixed stable geometric distribution $\delta$.

`StableSystem` records the ordinary and stable orbital quotients as
`SimultaneousTransfer.Tests.Q`, a surjective projection, and transfers
satisfying `Matching.IsTransfer`. The finite family `Proper G` supplies
the nonidentity elliptic terms of the central quotient sum, with smaller
semisimple dimension. The scalar is `Coefficient.iLevi` for the ambient
and Levi endoscopic data in `EllipticPair`, in that order. Nonelliptic
terms have coefficient zero by that definition. The indexing, the data
attached to each parameter, their compatibility with the Levi, the test
spaces and their geometric interpretation are inputs. The construction
works for any such diagram and any complex vector space as target.

`subtract` first defines the map on ordinary classes, using linear lifts
at smaller groups. `stable` evaluates this map on a lift at its own group.
`StableThetaStatement` states the recursive formula for `subtract` and
identifies the kernel condition `Descends` with recovery of the map after
projection. Under descent at the smaller groups the formula holds for
**any** lifts of the transferred classes. A family $F$ on stable classes
satisfies the displayed equation exactly when descent holds everywhere
and $F$ is `stable`. This formalizes the use of lower stability in the two
definitions. The geometric assertions that these kernel conditions hold
require separate arguments, including VIII.4.2 for compact theta.
