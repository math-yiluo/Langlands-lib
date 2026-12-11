# The Weil polynomial of a similitude in a rational Tate frame

Let \(X\) be an abelian scheme over a finite field \(k\). `TateFrobeniusFrameAgreement` says that a rational linear frame for its prime Tate module identifies the power \(F^m\) of scheme Frobenius with right multiplication by a similitude \(a\).

For \(m>0\), `hasWeilPointPolynomial_of_rightMultiplication_tateFrobenius` proves `HasWeilPointPolynomial` for \(a\) and cardinality \(|k|^m\). The rational polynomial of \(F^m\) is monic and separable, and its complex roots have Weil weight one for \(|k|^m\). Conjugating right multiplication through the frame shows that this polynomial also annihilates the underlying algebra element of \(a\).
