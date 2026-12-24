# Exactness and the parameter comparison for the torus L-group

`Langlands.Endoscopy.Cover.torusLGroup` proves `TorusLGroupStatement`,
the topological extension (2.2.2) and the parameter part of Corollary
2.2.4(3)–(4), T. Kaletha, *Covers of reductive groups and functoriality*,
§2.2, pp. 13–14 (`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).

For the Galois action on the torus cocharacters, `isLocallyConstant_torusAction`
from `Langlands.Endoscopy.Data.CorootRestriction` gives local constancy of
the whole integral action. The auxiliary result `lGroupAt` applies to any
such action of a topological group with closed points. In each evaluation
coordinate $m$, near $(s,a)$ the action on a variable character $b$ is
evaluation at the fixed $\rho(s^{-1})m$, a continuous coordinate. The
locally constant cocycle is continuous as well. The twisted product is
therefore a topological group by `NormalizedTwoCocycle.Extension.topologicalGroup`.
Its kernel inclusion has a continuous left inverse, the first coordinate.
Its image is the kernel of the second projection and is closed because
$\{1\}$ is closed. The second projection is open and surjective by the
product homeomorphism.

`liftCochain` sends $c$ to $w\mapsto(c(w),q(w))$. Its multiplicativity
is exactly the cochain equation with the positive factor $t(q(w),q(v))$,
so that $\partial c$ is the inverse of the inflated cocycle. Taking the
first coordinate recovers a continuous cochain by applying the same
multiplication law to a homomorphism over $q$. The projection condition
makes these assignments inverse on representatives. Conjugation by
$(a,1)$ sends $(b,s)$ to $(ab\,s(a^{-1}),s)$ by normalization on both axes.
Consequently the same $a$ witnesses a change by a coboundary and a conjugacy.
`Quot.congr` gives the induced bijection on classes. The argument does not
require a preliminary choice of a lift of $q$.
