# Stable conjugacy of marked real rotation embeddings

Kaletha–Mezo, arXiv:2605.06922v1, §5.2 around (5.2.2) uses rational conjugacy classes in a stable class of embeddings. In §6.10, p. 74, the comparison of embeddings uses $g^{-1}z_\sigma\sigma(g)$. Here the ambient twist is trivial. This module calculates in the signed plane model for the real group of AGIKMS, arXiv:2410.13504v3, Appendix E.1. It concerns the chosen marked rotations on the fixed real form. It makes no identification of a Whittaker base point or of an L-packet.

## Intertwiners over the complex numbers

Let $E,F$ extend charts $e,f$ with signs $s,t$. They have the same split coordinate pairing and carry their respective complexified tori to the same diagonal action. Write $r_E$ and $r_F$ for the two actions and $T=F^{-1}E$ for the complex orthogonal transition. The module proves $T r_E(a)=r_F(a)T$ for every complex torus point $a$. `Stable` asks for some such intertwiner of determinant one.

`RealEllipticStableStatement` states that every orthogonal intertwiner is of the form $T r_E(a)$ for a unique $a$. The linear algebra behind it is that the characters $a_i$ and $a_i^{-1}$ on all the isotropic lines are distinct, so a linear map commuting with the actions in split coordinates is diagonal. The cross pairing forces inverse coefficients on paired lines. The statement is the rigidity assertion over $\mathbb C$.

## Cocycle formula

`HasCocycle` expresses $r_E(z)=g^{-1}\sigma(g)$ on vectors for ordinary conjugation of the ambient space. The file proves uniqueness of $z$ from faithfulness. In split coordinates the real structures are signed exchanges with conjugation. Changing signs from $s$ to $t$ multiplies the result by the diagonal action of $t/s$, since each sign is self-inverse. Thus $T$ has cocycle $t/s$. Conjugation takes a rotation by $a$ to one by $\sigma(a)=\bar a^{-1}$, so the file proves that $T r_E(a)$ has cocycle

$$ (t/s)\,\sigma(a)/a. $$

Under the stated rigidity this computes the cocycle up to a torus coboundary for every intertwiner.

## Rational conjugacy and range

Under rigidity, all intertwiners have determinant $\det T$ since the complex rotations have determinant one. Hence `stable_iff` detects stable conjugacy by that determinant. For equal signs `ComplexChart.transition_det` identifies the determinant with its real counterpart. Combining this with real rigidity in `RealEllipticEmbeddingStatement` gives `rational_iff` and `label_iff`. Within a stable class two charts are conjugate under the real special orthogonal group precisely when their ordered signs agree, equivalently when their relative sign characters with respect to any common base agree.

Assuming existence of the complex charts, `realize` places any realizable signs in the stable class of $E$. If the transition determinant is negative one, conjugating the target real chart by `epsilon` changes this determinant by negative one and leaves its signs unchanged. Consequently `range` under the signature criterion gives the exact range of sign vectors in this stable class of marked rotations.
