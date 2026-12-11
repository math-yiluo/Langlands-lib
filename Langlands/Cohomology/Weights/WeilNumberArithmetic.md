# Arithmetic of Weil numbers

For an element of an algebraic extension of \(\mathbb Q\), `isWeilNumber_iff_algHom` expresses the Weil condition using every complex embedding of the extension. The proof uses the equality between the values of the element under embeddings and the root set of its rational minimal polynomial.

The product and integer power rules apply this criterion in the relative algebraic closure of \(\mathbb Q\) in \(\mathbb C\). Multiplication adds weights for a fixed positive cardinality \(q\), and an integer power multiplies the weight by the exponent. The natural power rule instead replaces \(q\) by \(q^n\) and keeps the weight fixed, using \(\operatorname{radius}(q^n,w)=\operatorname{radius}(q,w)^n\).

`weilWeightZeroUnits` is the subgroup of complex units that are algebraic over \(\mathbb Q\) and have all rational conjugates on the unit circle. The product and integer power rules give closure under multiplication and inversion.
