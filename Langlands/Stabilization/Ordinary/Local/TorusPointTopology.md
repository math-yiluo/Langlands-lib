# Character topology at a full decomposition place

`TorusPointTopologyStatement` compares two topologies on the same local
point group in the three-place argument of Arthur, *A stable trace
formula III*, §8, Lemma 8.1, pp. 118–124. The comparison relates the
continuity and regularity conditions in `TorusPointVanishingStatement`
to affine points and algebraic characters.

Let $E/F$ be a Galois extension of number fields splitting the affine
torus $T$. Choose a finite place $v$ of $F$ with just one place $w$
of $E$ over it and write $K=F_v$, $L=E_w$. Fix a `FullPlace` $P$ for
the representation $M$ of $G=\operatorname{Gal}(E/F)$, so the local
units are identified with $M$ after restriction. Write $D=X_*(T_E)$.
Take any additive identification $t:(M\otimes D)^G\simeq T(K)$ that,
after extending points to $L$, agrees with cocharacter evaluation via
$P.q$. This is the evaluation condition in `TorusPrincipalPointsStatement`.

Then `P.characterTopology t` is the usual affine point topology given
by evaluation of global regular functions. For every algebraic character
$\chi$ of $T_E$ and $x\in T(K)$, `tensorCharacter` for the integral form
$\langle\chi,-\rangle$ takes the value $\chi(x_L)$, with $x_L$ the
extension of $x$ to $L$. Thus excluding the kernel of such a tensor
character amounts to excluding the kernel of the indicated algebraic
character on extended points.

The comparison comes from the pure tensor formula for `splitCharacter`,
perfectness of the lattice pairing, and the fact that extension along
$K\hookrightarrow L$ induces the point topology from upstairs. The
statement does not specify which characters occur as roots in a given
ambient group.
