# Detecting the roots of the endoscopic group

The calculation in Langlands and Shelstad, *On the definition of transfer
factors* (1987), Lemma 3.2.D, uses the distinction between coroots trivial
on $s_T$ and those taking the value $-1$. The theorem `mem_endoscopic_roots_iff`
identifies the first set for compatible dual splittings. It proves
$$
  \alpha \in R_H \quad\Longleftrightarrow\quad s_T(\alpha^\vee)=1.
$$
Here the roots of $H$ are represented by the range of the smaller root map.
The root subpairing matches roots together with their coroots.

A dual root homomorphism in the endoscopic group has weight trivial on
$s_T$ by the centralizer condition. Conversely, take a dual root homomorphism
$u$ in the ambient group with that weight. Each $u(d)$ commutes with $s$,
so conjugation by $u(d)$ preserves the identity component of the
centralizer. This follows by mapping the connected component continuously
into the centralizer, fixing the identity.

Choose a torus point $t$ by evaluating the root at the scalar $2$ in the
dual torus construction. Its value on the coroot is $4$ by the root-coroot
pairing. The common dual torus lies in the endoscopic group, hence so does
$$
  j(t)u(d)j(t)^{-1}u(d)^{-1}=u(4d-d).
$$
Taking $d=c/3$ gives every $u(c)$ without a continuity hypothesis on $u$.
The two splittings characterize their dual roots by the corresponding
nontrivial homomorphisms. Injectivity of the root and coroot maps now
translates membership back to the original roots.
