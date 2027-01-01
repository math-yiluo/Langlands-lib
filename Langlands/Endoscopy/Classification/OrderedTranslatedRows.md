# Central translations of ordered rational rows

Consider an ambient and a Levi matching chart over a nonarchimedean
local field of characteristic zero. Each chart comes with the complete
lists of [OrderedOrbital](OrderedOrbital.md). On the source these index
rational orbits of matches. On the target a **pair** of indices labels a
rational orbit in the stable class in the auxiliary group. Both lists use
the row maps of the given charts, with no injectivity requirement on those
maps.

`CentralNorm` asks for central rational points $z$ on the source Levi
and $w$ on the auxiliary Levi, with central projection of $w$. Centrality
is scheme theoretic. A single element $t$ of the pinned source torus over
the algebraic closure must map to $z$ under the torus embedding and to
the projection of $w$ under the norm torus homomorphism followed by the
target embedding. This condition concerns the two multipliers, independently
of the twisted origins and of any evaluation of a transfer factor.

`TranslatedRowsStatement` assumes `CentralNorm`, forward compatibility of
the two norm charts along the specified Levi inclusions and Galois stability
of the Levi norm relation over rational targets. Fix a power $n$ and two
strong auxiliary rows $\delta$ and $\gamma$ in the respective charts.
The incidence condition is geometric conjugacy of the inclusion of
$w^n\gamma$ with $\delta$ upstairs. The initial Levi point $\gamma$ need
only belong to the Levi row domain. In particular the statement does not
require its initial inclusion to be ambient regular.

The conclusion `Classes.Reindex` asserts a bijection from the full Levi
source list to the ambient source list, carrying representatives to rational
conjugates of their inclusions after multiplication by $z^n$. It also
asserts a joint bijection of the two lists of ordered pairs, with the same
condition upstairs using $w^n$. The source lists may both be empty.

This internal class comparison combines [LeviFibers](../SimultaneousTransfer/LeviFibers.md)
with [LeviForward](../SimultaneousTransfer/LeviForward.md) and the stable
transversals of [Auxiliary](../SimultaneousTransfer/Auxiliary.md). It
isolates the rational class calculation in the central translation step
motivated by Hiraga, *On functoriality of Zelevinski involutions*, §§5–6.
Choosing Weyl labels, testing chamber membership, comparing centralizer
measures and comparing the scalar factors are separate questions.
