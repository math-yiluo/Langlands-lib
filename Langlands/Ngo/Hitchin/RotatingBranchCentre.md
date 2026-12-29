# Detecting the centre of a translated branch

Let $i$ map a scheme $W$ into the pullback of a cover $Z$ to a disc, and let
$j$ be its translate by a deck transformation $g$. Suppose that every point
of $W$ specializes to $z$, and that the projection of $i(z)$ to $Z$ is a
closed point $y$.

`Branch.range_of_fix` assumes $Z$ locally of finite type over an algebraically
closed field $k$, with $g$ defined over $k$. If $g$ fixes $y$, it fixes the
canonical morphism from the spectrum of its residue field. Indeed the residue
field identifies with $k$, and the rational point with image $y$ is unique.
The maps $i$ and $j$ thus agree on the residue field of $z$ by comparison of
the two projections. When $i$ is an open immersion its image contains $j(z)$
and hence every generalization $j(w)$.

Conversely, `Branch.fix_of_meet` assumes $i$ is a closed immersion. If some
$j(w)$ lies in its image, so does $j(z)$ by specialization. Write $j(z)=i(t)$.
Projecting the specialization from $t$ to $z$ along the original branch gives
a specialization from $g(y)$ to $y$. Since the automorphism $g$ takes closed
points to closed points, $g(y)=y$.
