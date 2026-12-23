# Existence of an integral face embedding

`LocalFaceModelStatement` isolates a geometric input to the comparison
of ordinary terms in Halleck-Dubé, Lemma 16.14, equation (16.2.2), p. 154.
It is a derived formulation for comparing independently given models.

Fix a nonarchimedean local field of prime characteristic and a finite
unramified quotient of its Galois group. Take two `LocalLevi` data
`C` and `C'` for this quotient, each satisfying `LocalLevi.Integral`.
Let $\nu$ be a rational cocharacter of the common torus of `C`. Suppose
there is an integral linear isomorphism $d:X'\to X$ of the character
lattices intertwining the quotient actions, and a bijection $r$ from
the roots of the second ambient group onto the roots of the first
that vanish on $\nu$. Require
$$
d\alpha'_j=\alpha_{r(j)},\qquad
\langle x,\alpha_j^{\prime\vee}\rangle
=\langle dx,\alpha_{r(j)}^\vee\rangle
\quad (x\in X').
$$

The assertion is that `C.FaceModel C' ν d` is inhabited. In particular,
the second ambient model admits a closed immersion into the first,
representing the centralizer of $\nu$ on the generic fibre. An
isomorphism from the first torus to the second makes the inclusions
commute and pulls back geometric characters by $d$. This assertion
requires no identification of the two distinguished base Levi subgroups.
Their comparison uses additional root membership conditions in
`LocalLevi.FaceModel.embedding`.
