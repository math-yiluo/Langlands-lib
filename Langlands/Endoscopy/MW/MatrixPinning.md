# The matrix pinning in the transfer factor convention

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.5, p. 9, identify the dual of the endoscopic group by the
action of lifts preserving a pinning. `Langlands.Endoscopy.MW.MatrixPinningStatement`
expresses this prescription in the coordinates of
`Langlands.Endoscopy.TransferFactor.IsDualGroupData`.

Let $d$ be rational splitting data for $H$ over $K/F$, and let
$q:W\to\operatorname{Gal}(K/F)$ be a group homomorphism. Fix a closed
matrix embedding $R$ of the canonical complex dual of $d$ whose image
on complex points is the kernel of a matrix extension $L$ of $W$.
Assume that each $w$ has a lift in $L$ whose conjugation implements the
pinned dual action of $q(w)$. These are the representation and lift
conditions in `RealizesMatrixAction`. The lifts can be chosen individually.

Then the embedding of the dual torus given by $R$ composed with
`Ngo.dualSection` admits simple root homomorphisms making it dual group
data for $L,d,q$. In particular the torus is self-centralizing in the
kernel and its nonzero roots are precisely the coroots of $d$. For the
matrix extension of an endoscopic datum this is the predicate
`TransferFactor.IsEndoscopicGroup`.
