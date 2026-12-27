# Geometry of the untwisting fibre product

`UntwistingGeometryStatement` isolates the change of quotient torus
in Mœglin–Waldspurger, volume I, III.2.3, p. 325, in particular
(i), (iv) and (vi). It applies over a field $k$. Write $H,D$ for the
preliminary groups denoted by $H',D'$ there. Assume $H$ is quasi-split
connected reductive, $D$ is a torus, $i:G\to H$ is a closed embedding
and $q:H\to D$ presents the fppf quotient by $i(G)$.

Let $P$ be a torus and $f:P\to D$ a homomorphism with torus kernel
admitting a group section over an algebraic closure. These are the
geometric properties supplied by `TorusImageStatement` in the
non-archimedean construction of III.2.2. In particular, the section
is required only after base change, so the map on rational points
can have proper image.

For $W=H\times_D P$ let $a,b$ be the projections to $H,P$.
The conclusion gives a quasi-split connected reductive group $W$.
It records the extra fact that $a$ is an fppf quotient with central
torus kernel. There exists a closed normal embedding $j:G\to W$
with $a\circ j=i$ such that $b$ presents the fppf quotient by
$j(G)$. Here `RelativeRoot.IsFppfQuotient` imposes flatness,
surjectivity, local finite presentation and equality of subgroup
functors with the full kernel. The preliminary extension is an input.
The twisting fibre and the assertions on rational points are separate.
