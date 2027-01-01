# Two indices in the endoscopic jump formula

`RealWallIndicesStatement` separates the finite counts in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.4.5 (5)–(6), pp. 1050–1052, and (18)–(20), pp. 1059–1061.

## The two Levi coefficients

In the diagram on p. 1051, `T` denotes the middle group of the top row
and `C` its rightmost group. The image of `project` from $K_1$ into $T$
is $K_2$, the kernel of the surjection to $C$. Its own kernel is $K_3$.
`R` is the quotient whose inverse order is the stable index for the
endoscopic root. The hypotheses include the root calculation
$|C|=m|R|$ and $l=ml'$ for the original and endoscopic coroot lengths
and the same positive integer multiplier $m$. This multiplier differs in
meaning from the notation $m$ for $|T|$ in the book. Then

$$ |K_1|^{-1}|R|^{-1} l' = |T|^{-1}|K_3|^{-1} l. $$

The statement uses the group maps and root comparison as data. It does
not construct the dual groups or identify their root systems.

## The compact fibre

`WallLifts` records the surjection from a set of $2^c$ conjugacy classes
onto the compact lifts $Q$ above the original inner form. Here $c$ is zero
or one. The split and compact component indices are $i$ and $j$. The
geometric identification of the fibre at the distinguished lift gives
$|F|j=i$, with $j>0$. The conclusion is $i|Q|=2^c j$.

If the two limits of the compact trace $g$ are $a$ and $-a$, and each
lift agrees near zero off the wall with $g(r)$ or $-g(-r)$, then
$i\sum_{y\in Q}j^{-1}v_y(r)-2^c g(r)$ tends to zero from both sides.
This form of the comparison uses compact antisymmetry, as on p. 1061.
