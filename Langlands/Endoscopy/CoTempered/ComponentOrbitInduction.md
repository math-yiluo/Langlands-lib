# Induction in stages on a fixed orbit grade

This is an internal reduction for the component comparison in the setting of
AGIKMS §4.2 and Appendix B, especially Proposition B.3.2(2a). It uses the
criterion `Support.Matches` from `ComponentFixed`.

Write $P=MU$ for the parabolic of a stable face in the connected group $H$,
and $p:P\to M$ for the projection. Let $Y$ be a representation of $P$ and
$J\le M$ with compact left quotient. Suppose that $E$ identifies the
coinvariants of $Y$ by $\ker p$, restricted to $M$, with compact induction
of $\xi$ from $J$ to $M$. Take $R=p^{-1}(J)$ inside $P$ and suppose $p$
is continuous. Then `direct` identifies smooth induction to $H$ of the
parabolic coinvariants of $Y$ with smooth induction from $R$ of $\xi\circ p$.
The coefficient $\xi$ includes any character corrections.

`toNormal` identifies the relations for trivial localization with those for
ordinary coinvariants by $\ker p=U$. In `normal_action`, the difference
between $b\in P$ and its Levi projection acts trivially on those coinvariants.
This extends $E$ to $P$ after replacing compact induction by smooth induction
using compactness of the quotient. Induction in stages now gives `direct`.
For $f(x)=[y]$, `direct_eval` computes its image at $x$ as $E([y])(1)$.

Suppose the desired piece has this direct induced model and its operator acts
by precomposition with $\theta^{-1}$ and a coefficient operator $T$. For an
operator $B$ on $Y$, `matches_of_direct` only requires
$E([By])(1)=T(E([y])(1))$ for all $y$. The proof evaluates the two sections
in `Matches` at $x$ and $\theta^{-1}x$ using the chosen representatives
$By$ and $y$, then applies extensionality.
