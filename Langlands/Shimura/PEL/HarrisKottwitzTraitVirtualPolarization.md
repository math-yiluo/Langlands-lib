# The polarization multiplier at a Harris trait fixed point

For a represented fixed tuple over the geometric residue field, let \(\sigma\)
be arithmetic Frobenius to the power \(m\), let \(f\) be the relative
Frobenius over \(\sigma\), and let \(e\) be the prime-to-\(p\) isomorphism
from the Frobenius pullback of the second translate to the first translate.
The virtual Frobenius is \(e\circ f\) in the rational category.

`FixedTuple.traitFrobeniusMultiplier` is the rational unit
\(q_v^m c_e\), where \(q_v\) is the cardinality of the residue field and
\(c_e\) is the image in \(\mathbf Q\) of the polarization unit of \(e\).
`FixedTuple.traitFrobenius_polarization` proves that pullback by virtual
Frobenius acts on the rationalized polarization by this scalar.

The proof clears the denominator of the prime-to-\(p\) polarization and
applies `DualWitness.relativeFrobenius_pullbackMap` to the actual polarization.
Rationalizing allows cancellation of that denominator. Rationalizing the
polarization equation for \(e\) gives the second factor by functoriality of
dual pullback.

This is the polarization calculation for a fixed point in Kottwitz,
*Points on some Shimura varieties over finite fields*, JAMS 5 (1992), §16,
pp. 429–430.
