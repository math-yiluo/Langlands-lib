# The Weil adjustment by principalization

`virtualWeilAdjustment` proves `VirtualWeilAdjustmentStatement`. Write
\(D\) for the part of the principal divisor of \(g\) above \(p\), obtained
by filtering the finitely supported function `principalDivisor g`. With
\(h\) the class number, the class of \(hD\) is the identity by the order
of the finite class group. `divisorClass_eq_one_iff` supplies \(x\in M^\times\)
with divisor \(hD\). The proof of `valuation_of_principal` uses the valuation
of the principal idèle to convert the additive order to the multiplicative
valuation, with a minus sign. Thus \(v(x)=v(g)^h\) above \(p\) and \(v(x)=1\)
elsewhere.

Take
\[
  s=2h,\qquad \pi=p^{rh}\frac{x}{j(x)},\qquad t=g^s/\pi .
\]
Pullback along \(j\) preserves the value of the rational prime. By
`finitePlaceEquiv_valuation` we have \(v(j(x))=v(j(g))^h\) above \(p\)
and \(v(j(x))=1\) elsewhere. At a place above \(p\) the multiplier hypothesis
then gives
\[
  v(\pi)=v(p)^{rh}v(g)^h/v(j(g))^h=v(g)^{2h}\le 1.
\]
This makes \(t\) a unit there. Away from \(p\) the displayed expression for
\(\pi\) has value one. The valuation criterion puts \(\pi\) in the ring of
integers.

The complex conjugation hypothesis gives \(j^2(x)=x\) by injectivity of one
complex embedding, so \(\pi j(\pi)=p^{rs}\). To prove weight one,
`weil_of_conjugate_mul` extends each embedding of \(\mathbf Q[\pi]\) to
\(M\) by algebraic closedness of \(\mathbf C\) and takes the nonnegative
square root of the resulting norm square.

This implements the adjustment of R. Kottwitz, *Points on some Shimura
varieties over finite fields*, JAMS 5 (1992), proof of Lemma 10.12,
printed pp. 408–409, especially (1)–(3) on p. 409. It uses the ideal
class group in the chosen field to construct the two factors directly.
The virtual abelian variety and the return to period \(r\) are separate
geometric issues. `kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
