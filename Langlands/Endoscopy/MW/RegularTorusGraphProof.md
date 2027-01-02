# Proof of independence of the torus graph

The inclusion of a fixed graph in the union follows from the defining
witnesses. For the other direction take two sets of coordinates
$(t,x,y)$ and $(r,x',y')$. Use the target centralizer calculation from
`NormTargetRegular` at both points, as in `NormCentralizerMap`. The element
$d=y'y^{-1}$ conjugates the target parameters into each other, so it also
conjugates their centralizers. These are both the pinned target torus.

Lift this normalizing action by Weyl compatibility to $z$ fixing the source
origin. The transported parameter and $r$ have the same image by $\xi$.
A torus element $i(u)$ therefore corrects the difference by twisted
conjugation. The product $z i(u)x'x^{-1}$ fixes the pinned expression at
$t$. Strong regularity puts it in the source torus, say equal to $i(v)$.
Thus $x'=i(u)^{-1}z^{-1}i(v)x$. For any source parameter $s$, the factors
$i(v)$ and $i(u)$ drop out of conjugation before and after transport by
$z^{-1}$. The corresponding target parameter transforms by $d$. This gives
the two equations for the second graph with a common new parameter.
