# The point equation for two normalizer words

This is a twisted space calculation for the comparison of pinning
words in the relative term of Mœglin–Waldspurger I.6.3(13). It uses
`TwistedCoordinates` and supplies the torus coordinate and point
equation of `SignedAction.Words`.

Let $n_h$ and $m_h$ be the ambient and second words. Assume their
actions on the torus agree after transport by $g$, and that the torus
is its own centralizer in the group of the words. The two action
formulas show that
$$
 n_h\,h(g)\,m_h^{-1}g^{-1}
$$
commutes with the image of every torus element, using surjectivity of
the action of $h$. Thus this ratio has a torus coordinate $x_h$.

Assume also the placement of $y$ at coordinate $v$ by $g$, the two
action compatibilities of `Normalizers.Alignment`, and that the
ambient and second actions preserve the origin and $y$ respectively.
Applying the ambient action to the placement transports $v$ to $h(v)$.
On the other side the second action fixes $y$, so the new conjugator
is $j(x_h)g$. The change of coordinates formula gives
$d(x_h)=v^{-1}h(v)$. The construction `Alignment.words` still needs
the two multiplication formulas on generators.

`TwistedCoordinates.dual` uses the space of an automorphism $\theta$
with origin $1$. It assumes the torus embeddings, commutation of their
images after projection, and the differential $t\mapsto t/\theta(t)$
on the projected first torus. Commutation with the differential makes
the two orders in this quotient agree.
