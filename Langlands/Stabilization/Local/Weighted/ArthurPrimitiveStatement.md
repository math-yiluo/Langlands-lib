# A formula using only primitive rank-one coefficients

`ArthurPrimitiveLaws` combines Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.4(2),
p. 192, with the residual correction of II.1.5(1)–(2), pp. 194–196,
and the bound used in II.1.9(7), pp. 212–213. The formula below
is derived from those identities.

`RealizedCentralizerRoots` means that the centralizer roots are
obtained by restricting a finite crystallographic root set to a Levi
flat, omitting zero, and applying an injective real linear map into
the ambient coordinates. Let \(D\) denote the indivisible centralizer
roots and \(P\) orthogonal projection onto the ambient Levi flat.
Write \(p\) for the residue characteristic and
\(r(\xi)=\rho^{\rm Art}(\xi,u)\check\xi\) for the primitive vector
computed by `ArthurCorrection`, extended by zero outside the roots.
`primePowerTerms` is \(r(p\beta)+r(p^2\beta)\).

For every indivisible ambient restricted root \(\alpha\), the vector
`exceptionalVector` of the projected modified minus Arthur exponents is
\[
 \sum_{\substack{\beta\in D\\P\beta\in\mathbb Z_{>0}\alpha}}
     P\big(r(p\beta)+r(p^2\beta)\big).
\]
The actual logarithmic vector is this expression multiplied by
\(\log|p|_F\), with \(|\varpi|_F=q^{-1}\). The family uses the
imaginary half parameter. The integer relating \(P\beta\) to
\(\alpha\) contributes equally to the two normalizations and cancels.
Since \(p^3>6\), no higher power can occur.

The assertion includes the partition into centralizer strings and
identifies `ArthurBalance` with vanishing of these primitive sums.
In particular, balance follows if no indivisible centralizer root
surviving projection has its \(p\)-fold multiple among the roots.
The calculation takes place before integration and leaves the
quotient measure unchanged.
