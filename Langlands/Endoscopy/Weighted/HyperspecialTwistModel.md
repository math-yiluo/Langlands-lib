# The integral twist model at a hyperspecial twisted point

Use a connected reductive group $G$ over a nonarchimedean local field
$F$ of characteristic zero with a reductive integral model $\mathcal G$
and `WaldspurgerGroupBound`. Suppose $\alpha$ is an automorphism with
a positive prime-to-residue-characteristic power equal to the identity
and extending to an automorphism of $\mathcal G$. Take the neutral
fixed group $D\to G$ of $\alpha$. On geometric points write $N$ for
its image, $I=Z(G(F^{\rm sep}))^\alpha N$, and
$K=\mathcal G(\mathcal O_{F^{\rm nr}})$.

Let $\xi$ be a point of a twisted space for $G(F^{\rm sep})$ inducing
$\alpha$ on points. The integral coset is $K\xi$.
`HyperspecialTwistModelStatement` says that every surjection
$q:I\to C$ to a commutative group with kernel $N$ occurs as the
component map of an `IntegralTwistModel` for these subgroups, this
point and this coset. Allowing any presentation of the quotient
permits the same $C$ to be used after conjugating the twisted point.

In particular the model requires a single Galois element acting on
$K$ and $C$ compatibly with $q$. Its fixed points in $K$ must be
rational, and membership of the defect in $I$ must be detectable
using this element alone. Every component must have a central integral
lift realizable as a Frobenius defect. A defect in $K\cap N$ solvable
in $K$ must already be solvable in $K\cap N$. Finally conjugation of
$\xi$ by $k\in K$ stays in $K\xi$, and $a\xi a^{-1}\in K\xi$ forces
$a\in KN$. In the latter implication the element to use in the
geometric fixed-coset criterion is $x=a^{-1}$, since the coordinate
of $a\xi a^{-1}$ relative to $\xi$ is $x^{-1}\alpha(x)$.

These are the local ingredients of Waldspurger, *L’endoscopie tordue
n’est pas si tordue*, manuscript §5.7 (1), (3)–(5) and proofs of
(ii)–(iii), pp. 66–68. For the surviving classes of *À propos du
lemme fondamental pondéré tordu*, §5.4, pp. 152–153, $G$ here is the
Levi and $\xi$ is an integral conjugate of $\eta$. The support
criterion here uses the unramified integral coset, so it also applies
before restricting the conjugated points to rational points.
