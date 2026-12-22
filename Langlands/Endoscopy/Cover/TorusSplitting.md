# The splitting over the simply connected torus

The source is T. Kaletha, *Covers of reductive groups and functoriality*,
arXiv 2209.14357v2, §2.3, pp. 20–21, Construction 2.3.1
(`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).
The classical inputs are bounded cochain lifting as in §2.2, Lemma 2.2.1,
and ordinary torus Langlands duality, its functoriality and its unitary
criterion as in Appendix B, pp. 73–74, including Lemma B.1.

## The indexed torus extension

Let $f:N\to M$ be the map on cocharacters of the simply connected torus
to those of the universal maximal torus. On rational points write
$d:U\to T$ for this map. `analyticPull f` is the continuous dual map
$\widehat T\to\widehat T_{\rm ad}$. We work with any compact Galois group
$\Gamma$, continuous projection $q:W\to\Gamma$ and integral modules.
The formulas need no finiteness hypothesis on these modules.

A homomorphism $a:Y\to$ `HyperCocycle f` from a discrete abelian group
assigns to $y$ a pair $(z_y,c_y)$ with $\partial c_y=\bar z_y$. For the
larger kernel take the identity family, and for the pseudo-fundamental
kernel take `centralPair`. `FamilyPairs` consists of $(b,y)$ where $b$
is a bounded continuous Weil cochain with prescribed negative differential
$z_y$ as in `BoundedPairs`. The projection `familyIndex` is surjective
by bounded cochain lifting. Its kernel maps by `forgetIndex` to the kernel
of the torus differential. Using the latter's unitary correspondence gives
the evaluation pullback `familyExtension` with kernel $Y^\vee$. This
realizes the dual pullback formula of Construction 2.3.1 with cochain
representatives. The identification of this model with a pushout is a
separate assertion.

## Formula and statement

`correctedCocycle` sends $(b,y)$ to the ordinary cocycle
$$ w\longmapsto \overline{b(w)}\,c_y(q(w)). $$
The differential equations have opposite signs. `IsNaturalTorusLLC`
expresses functoriality of the two ordinary correspondences $L,J$ at $d$
for cocycles related by `analyticPull f`.

`TorusSplittingStatement` assumes those classical inputs, a locally compact
Hausdorff topological group $T$ and a continuous $d$. It asserts local
compactness and topological exactness of the indexed extension, boundedness
of the corrected cocycles, and existence and uniqueness of a continuous
homomorphism $\sigma$ lifting $d$ with the following evaluations. The
character coordinate of $\sigma(u)$ at $(b,y)$, viewed in $\mathbb C^\times$,
is $J(\bar b\,(c_y\circ q))(u)$. Uniqueness is relative to this evaluation
formula. In particular this assertion does not claim uniqueness of all
lifts of $d$.
