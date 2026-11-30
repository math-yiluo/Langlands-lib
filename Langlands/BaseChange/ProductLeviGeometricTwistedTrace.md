# Twisted trace expansion along the product-Levi geometric filtration

`productLeviGeometricTwistedTrace` expands the distribution of a
normalized Jacquet module of a normalized product-Levi induction. An
ordered support cut gives the geometric pieces, whose inducing
representations are transported refined Jacquet modules. On these pieces
the endomorphisms act pointwise by entrywise transport of the argument and
the Jacquet map on the coefficients.

Trace additivity first gives a sum on the actual successive quotients of
the support tail. The geometric comparison transports admissibility and
conjugates each quotient endomorphism to its geometric piece. Invariance
of the twisted distribution under these equivalences then gives the
claimed sum. The pointwise formula for each summand follows from the
compatibility of the geometric comparison with entrywise transport.
This is the trace expansion used in Rogawski, *Trace Paley–Wiener theorem
in the twisted case* (1988), Lemma 8.2, pp. 222–223.

In positive rank, `exists_productLeviGeometricTwistedTrace` constructs
the order and cut using the product-Levi geometric lemma's orbit
ordering. The tail enumeration consists of the minimal representatives
that preserve the coarse blocks. The standard intersection theorem
supplies the source and target refinements for each representative.
