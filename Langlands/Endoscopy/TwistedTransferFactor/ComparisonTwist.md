# The twist of the dual comparison cocycle

`ComparisonTwistStatement` gives the unique continuous cocycle $z$ in the original dual torus representing the endoscopic conjugation cocycle $a'$. In adapted coordinates it computes the twist difference of the original lift ratio and, for a realizable intermediary, the twist difference of the descended comparison $b$ as $(1-\theta)b(w)=s\,w(s)^{-1}z(w)^{-1}$.

Let $V$ be the [original dual section](AuxiliaryComparison.md), with embedding $k$ of the torus $C$ and Weil section $g$. Write $a'$ for `D.cocycle`, the particular representative in the conjugation identity of the endoscopic datum. The predicate `DualSection.InTorus` expresses the equality $k(z(w))=(a'(w),1)$. Uniqueness is among all functions satisfying these equalities. The existence and cocycle assertion use only the section data and the endoscopic datum.

Suppose $\theta,s$ give [adapted coordinates](TwistDescent.md). For the [intermediary](Intermediary.md) projection $p$ and an element $x$ over $w$, let $r$ denote the [lift ratio](LiftRatio.md) for the original group, so that $x=k(r(x))g(w)$ in the matrix group. The equation on lifts is
$$
 r(x)/\theta(r(x))=s/w(s)/z(w).
$$
If all Weil elements lift, use any dual pullback with second torus map $V.R.\iota$ and a difference map $\delta$ on it. For every auxiliary coordinate $l$ and function $b$ satisfying $b(p(x))=[l(x)^{-1},r(x)]$, the same formula holds for $\delta(b(w))$. The actual comparison of the two sections has this representative by [AuxiliaryComparison](AuxiliaryComparison.md). The computation does not require an independent cocycle hypothesis on $b$.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §2.1 (2.1.4a), §4.4 pp. 41 and 44–45, (4.4.1)–(4.4.2). The computation retains the chosen cocycle representative and works for any auxiliary coordinate giving the stated descent.
