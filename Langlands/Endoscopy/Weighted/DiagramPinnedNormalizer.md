# Weyl actions of the neutral fixed group

Let \(K\) be algebraically closed of characteristic zero. Let \(G\) be a
connected reductive group with split pinning \(p\) and maximal torus \(T\).
Let \(\theta\) preserve the pinning, with \(\theta^m=1\) for some positive
integer \(m\). Write \(i:J\to G\) for the neutral component of the fixed
subgroup, in the sense of `IsConnectedFixed`.

`DiagramPinnedNormalizerStatement` states that for each automorphism \(w\)
of the group scheme \(T\), the following conditions are equivalent.

* Some \(x\in G(K)\) acts on \(T\) by \(w\) under conjugation and
  \(w\theta_T=\theta_Tw\), where \(\theta_T\) is the action on \(T\).
* Some \(y\in J(K)\) has \(i(y)\) acting on \(T\) by \(w\) under conjugation.

In both conditions `IsNormalizingPoint` expresses equality of morphisms
from \(T\) to \(G\). In particular the representative in \(J\) realizes
the prescribed action on the **whole** torus \(T\).

## Origin and argument

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2,
p. 149, uses a lift of a twist-invariant Weyl element in the connected
fixed group, both on the dual side and in choosing \(n_M\). This statement
isolates the geometric lifting step. Passage to a simply connected cover
and choices of integral representatives are separate questions.

One way to see the lifting mechanism is to use the sum \(\lambda\) of the
positive coroots and the sum \(e\) of the pinned simple root vectors.
Both are fixed. The cocharacters \(\lambda\) and \(w\lambda\) lie in
\(S=(T^\theta)^\circ\). Regularity gives \(Z_G(\lambda)=T\), so \(S\)
is maximal in \(J\). Also \(e\) lies in the Lie algebra of \(J\).
Choose a representative \(a\) in \(N_J(S)\) moving \(w\lambda\) into
the chamber of \(\lambda\) for \(J\). It normalizes \(T=Z_G(S)\).
The resulting cocharacter defines the same parabolic in \(J\) as
\(\lambda\), so its parabolic Lie algebra in \(G\) contains \(e\).
Every simple root therefore pairs nonnegatively with that cocharacter.
Uniqueness of the dominant member of the \(G\)-Weyl orbit gives
\(a(w\lambda)=\lambda\). Hence \(i(a)x\) centralizes \(\lambda\) and lies
in \(T\), so \(a^{-1}\) gives the desired representative. The converse
follows because conjugation by a fixed point commutes with \(\theta\).
