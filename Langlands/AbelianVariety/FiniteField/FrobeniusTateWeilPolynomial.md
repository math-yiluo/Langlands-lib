# A Weil polynomial for rational Tate Frobenius

Let \(A\) be an abelian scheme over a finite field \(k\). The two injective maps into the rational endomorphism algebra of \(A\) identify the minimal polynomial of its scheme Frobenius with the polynomial used in `FrobeniusWeilProof`. The theorem `isWeilNumber_of_aeval_frobeniusMinimalPolynomial` applies the Weil bound for abelian varieties to each complex root and expresses the result in `Cohomology.Weights.IsWeilNumber`. The cardinality in the weight is \(\#k\).

For each prime \(\ell\), `rationalTateFrobeniusWeilPolynomial` packages this rational polynomial with its monicity, separability, and annihilation of scheme Frobenius acting on the rational prime Tate module. Finiteness of the rational endomorphism algebra gives integrality of Frobenius, and `RationalFrobeniusIntertwiners` supplies separability and the annihilation identity.

The Weil bound used here is the theorem for abelian varieties over finite fields in Mumford, *Abelian Varieties*, §21, pp. 203–206.
