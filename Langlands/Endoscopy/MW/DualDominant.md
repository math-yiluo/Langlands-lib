# Dominant cocharacters in the complex dual

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.3, p. 60, choose a pinning making the dual parabolic and Levi
standard and then use a pinned Galois action stabilizing the pair.
`Langlands.Endoscopy.MW.DualDominantStatement` gives a way to make this
choice when the pair is defined by a cocharacter. It is a derived
statement about the canonical complex dual.

For any cocharacter $i$ of the dual group, there is exactly one
$x$ in the original character lattice $X$ such that the dual torus
cocharacter of $x$ is conjugate to $i$ and
$\langle x,\alpha^\vee\rangle\geq 0$ for every original simple root
$\alpha$. Here conjugation is by a single complex point and the equality
is an equality of group scheme morphisms.

For each based automorphism $a$ of the original datum, the pinned dual
action of $a$ preserves the conjugacy class of $i$ if and only if $a$
fixes $x$. Thus an action preserving the class yields a fixed lattice
vector defining the standard pair. The result includes cocharacters
lying on chamber walls and the zero cocharacter.
