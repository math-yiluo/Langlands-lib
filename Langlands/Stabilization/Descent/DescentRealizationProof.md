# Unramified realization of a descent cocycle

`descentRealization` proves `DescentRealizationStatement`. It gives the datum
and torus equivalence criterion in a fixed chart from Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.6.4, pp. 838–844.
The key point is to construct the group with a crossed lift while retaining
the original cochain $t$ in the presentation. The inertia hypotheses concern
this original cochain.

## Correcting the lift

By `HasLift` there are a crossed lift $u$ and a quotient torus element $b$
with $q(u(w))=q(t(w))b^{-1}w_S(b)$. Choose $x$ with $q(x)=b$. In `exact_lift`
we set

$$u_0(w)=u(w)x\sigma_w(x)^{-1}.$$

The action law $\sigma_{wv}=\sigma_w\sigma_v$ gives the crossed equation
for $u_0$, and equivariance of $q$ gives $q(u_0(w))=q(t(w))$. Continuity
in matrix coordinates follows from that of $j\circ u$ and the identity
$j(\sigma_w(x))=r(w)j(x)r(w)^{-1}$ with $r$ continuous. This argument uses
no continuity assumption on $t$ itself.

## The central cocycle and the datum

The ratio $u_0(w)t(w)^{-1}$ lies in $\ker q$. Its image under $j$ belongs
to the connected fixed torus $U$, so faithfulness of $j$ makes the ratio
$\theta$-fixed. Thus `lift_defect` identifies the defect of the `DescentLift`
built from $u_0$ with the obstruction of the original pair, in the sign
convention of (2) on p. 841,

$$z(w)=j\big(t(w)\theta(t(w))^{-1}s\,\sigma_w(s)^{-1}\big).$$

The second cycle equation gives
$p(t(w)\theta(t(w))^{-1})=p(s)^{-1}p(\sigma_w(s))$. Hence the element
inside $j$ maps to $1$ under $p$, proving centrality by `kerP`.
`DescentSectionStatement` gives the cocycle law for $z$. With closedness,
semisimplicity and the prescribed local class equalities it also gives a
global datum $G$ with cocycle $z$ and section matrix $c(w)=j(u_0(w))^{-1}r(w)$.

## Recovering the presentation

The fibre description in `DescentSectionStatement` tests membership over
$w$ by right multiplication by $c(w)^{-1}$. For the desired lift,
`return_lift` computes

$$j(t(w))^{-1}r(w)c(w)^{-1}=j(t(w)^{-1}u_0(w))\in U.$$

Every twist-fixed element of $j(T)$ commutes with $j(s)\widehat\theta$.
Taking identity components gives $U\subseteq\widehat G'$, the neutral
centralizer, proving fibre membership. Conversely any $j(x)\in\widehat G'$
commutes with $U$ because $T$ is abelian. By `MaximalFixed` it lies in $U$,
so $q(x)=1$. This proves `intersection`. Regularity of the input cycle gives
continuity of $q\circ t$ and completes the presentation with exactly $t,s$.

`DescentInertiaStatement` now applies to the supplied pointwise lifts at
finite places outside $V$, giving (4) on pp. 842–843. Finally,
`DescentChartStatement` says that a second presented datum in the chart
is equivalent to $G$ by some $j(x)$ exactly when its pair is
$(q\circ t,p(s))\,\partial b$ for some $b$ in the quotient torus.
The three statements are explicit premises. The construction assumes the
cohomological lift and the inertia comparisons and concerns only the datum
part of the image assertion for $J(H)$.
