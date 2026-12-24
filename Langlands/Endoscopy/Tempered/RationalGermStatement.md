# Rational induction and the stable scalar

`RationalGermStatement` combines the connected comparison of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
Appendix D.2, with the regular coefficient and Fourier normalization
calculations of D.4–D.5. It is a conditional specialization to the
rational-point induction and the packets of `Generic.Induction`.

Let \(F\) be a nonarchimedean local field of characteristic zero. In a
connected reductive group take a maximal split torus, a generic
cocharacter \(\nu\) and a dominant cocharacter \(\zeta\) for its chamber.
Write \(P=MN\) for the parabolic of \(\zeta\) and \(U\) for the radical
of \(\nu\). Use continuous simple coordinates with a compatible aligned
normalizer element. The ambient Whittaker character is
\(\chi(x)=\psi(\sum_\alpha C_\alpha(x))\). The Levi datum uses its
restriction to the standard part of \(U\). The subgroup and character
identifications for both Whittaker data are hypotheses.

Take an inducing `SmoothPacket` with `SmoothConjecture` for this Levi
normalization. Require unitarizability and one-dimensionality of each
nonzero Whittaker space in it. Independently, take `EndoscopicPacket` at
a centralizer element with `LowerStrong` for every target Whittaker datum.
The parameter and realization data, the parabolic lift \(W\), and the
matching relation are supplied. The statement does not derive their
compatibility with a specified endoscopic construction.

Index the sum by inducing classes fixed by the Levi automorphism of \(W\).
Let \(R_b\) be normalized smooth induction of that member, with the
specified half modulus. Take a self-intertwiner \(A_b\) on each induction.
Assume that on one nonzero embedded generic irreducible copy the operator
acts as the identity. For the given Haar measures set
\[
 I(f)=\sum_b \operatorname{tr}\bigl(A_b R_b(f)\bigr),\qquad
 S(f')=\sum_j \langle 1,\pi'_j\rangle\operatorname{tr}\pi'_j(f').
\]
These are `operatorSum` and the weighted distribution of the endoscopic
packet on their respective Schwartz–Bruhat spaces.

The inductions are admissible and admit finite splittings. There is a
nonzero test with \(I(f)=1\). For any such splittings take `GermTransfer`
on their occurrence family and the target packet with its indexed
Whittaker data. This includes the character germs, lattice comparisons,
common rank, orbit rows, matching neighborhoods, contracting ray and
regular slices. It requires the Weil data and Kottwitz identities for
this very \(\psi\), the Whittaker and opposite factor comparison, and
coset volume and integral identities with inverse distinguished factor
in the latter. Then
\[
  \frac{\gamma_\psi(\beta/2)}{\gamma_\psi(\beta'/2)}\Delta(a_0)=1,
\]
where the forms are evaluated on the diagonal. If \(S(f')=c I(f)\) on
**all** matching pairs, then \(c=1\) and \(S(f')=I(f)\) on those pairs.
No matching condition is imposed on the separately obtained normalized test.
This comparison concerns connected groups. The restriction on tests and
representatives for even orthogonal groups in Remark D.2.2 needs the
separate component argument.
