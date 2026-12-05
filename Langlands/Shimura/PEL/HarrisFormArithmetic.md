# Finiteness and parity of the locally standard Harris form classes

The fields and the central simple algebra are finite over `ℚ`.
The proof transports them to universe-zero copies, with the
algebra maps and the involution carried by equivalences. The
calculation below applies to these copies. It then transfers back
to the original datum by `harrisFormArithmetic_of_equiv`.

The even-degree case gives a singleton by `harrisFormClasses_subsingleton_of_even`.
For odd degree, choose the central representative supplied by
`harrisCentralForm_surjective_of_odd`. Its principal idele has a factorization
by a positive rational, an integral idele and an idele norm. Use the class of
the integral idele modulo the local power-residue kernel.

Equal residues make the ratio of the two integral ideles an idele norm.
The two normalized factorizations then make the principal idele of the ratio
of the central units, divided by the ratio of their positive rational factors,
an idele norm. The cyclic Hasse norm theorem supplies a field norm.
`harrisCentralForm_class_eq_iff_of_odd` identifies the original form classes.
This proves injectivity into the finite local power-residue quotient.

This gives `HarrisFormArithmeticStatement`, with Kottwitz's classification
by parity and a finiteness proof using the normalized ideles and local
norms. See R. E. Kottwitz, *Points on some Shimura varieties over finite
fields* (1992), §§7–8, printed pp. 393–394 and 398–400.
