# Lower formulas and lifts of a proper product

`LateLowerLiftsStatement` derives the proper product premise of `LateStableValuesStatement` at a symmetric transferred test. It uses the smaller-degree stable formulas as in Arthur, *The Endoscopic Classification of Representations*, Corollary 4.1.3 and the remark on p. 170, applied at (7.4.7), and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §8.4, (8.4.1)–(8.4.2). It combines [LateLowerClasses](LateLowerClasses.md) with the tensor calculation of [LateSmaller](LateSmaller.md).

At the datum \(e\) of a Hecke system \(H\), use `ClassProduct` for the component of the class expansion \(C'\) with the composite of the transfer at \(e\) and the specified ambient class map \(q\). The test \(f\) is symmetric under the given symmetries of \(H.Y(e)\). The ambient parameter \(\psi\) is elliptic. The lower-rank support, exhaustion and ambient separation and injectivity conditions of `LateLowerClassesStatement` are assumed.

`LiftFibres` gives each lift \(p\) on the product a pair of fitting lower labels. At each such pair the fibre of this map is identified with the product of the two sets of lower lifts. Orders and signs multiply and the supplied value at \(p\) is the tensor pairing of the lower transfer forms on the specified tensor test. `LowerTerms.Induction` asks for the stable formula on symmetric tests at elliptic parameters **before** applying the relabelling of each lower embedding. It is imposed only at the corresponding lower labels, in strictly smaller degrees.

For the product fibre \(Q\) at \(f\) the conclusion provides `Q.Dictionary` and `HasSum Q.term` with sum \(H.\mathrm{contribution}(P,q,C',\psi,e)(f)\). The same component equals
\[
  \sum_p \mathrm{order}(p)^{-1}\,\mathrm{sign}(p)\,\mathrm{value}(p).
\]
In `LateStableValues` these functions are the part orders, split parity characters and transferred values at the elements of the lifts. The theorem assumes the factorization and identifications within each fibre. It does not assert the existence of matching tests or identify the lifts of an arbitrary Hecke system.
