# Detecting a split torus at a full finite place

Let $E/F$ be a finite Galois extension of number fields. A `FullCompletion F E`
specifies a finite place $v$ of $F$ and a place $w$ of $E$ that is the unique
place above $v$. Suppose $T$ is a commutative group scheme over $F$ whose
base change to $E$ is a split torus. `FullTorusSplittingStatement` says
that $T_{F_v}$ is a split torus if and only if $T$ is a split torus over $F$.

This criterion is derived from the decomposition group argument in Arthur,
*A stable trace formula III*, §7, proof of Lemma 7.2, p. 99. There one
wants to extend a global field so that a torus splits while retaining the
specified completion. Applied over a decomposition field, the criterion
explains why splitting over that completion suffices. Indeed, every
$F$-automorphism of $E$ acts at $w$. If the torus splits over $F_v$, these
automorphisms act trivially on characters after scalar extension to $E_w$,
so they already act trivially on the characters over $E$. The statement
assumes a splitting extension with a unique place above $v$ and makes no
existence assertion about the choice of extension.
