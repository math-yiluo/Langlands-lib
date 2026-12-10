# A leading coefficient shared through a Langlands quotient

Suppose two normalized inductions from Langlands data have a common
irreducible Harish–Chandra quotient. Given the basic induction,
scalar opposite intertwining, and normalized coefficient limit
statements, `CommonLanglandsQuotientLeadingCoefficientStatement` produces
a matrix coefficient of the second induction with the normalized ray
limits for both inducing data. Each limit is a coefficient of the
corresponding inducing representation. The first limit is nonzero for
some element of its zero Levi, on every ray strictly positive on its
parabolic roots.

The construction uses the leading pairing of Borel–Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, second edition (2000), IV.4.4(1) and IV.4.5, in the
comparison of quotients studied in IV.4.9.

In the Lean proof, admissibility implies that the closure of the first
quotient kernel meets the Harish–Chandra space in that kernel, using
the closure identity of Knapp, *Representation Theory of Semisimple
Groups* (1986), Corollary 8.10, p. 212. The orthogonal complement of
the closure has a nonzero Harish–Chandra vector and is stable under
the compact action. A compact translate gives a test vector with
nonzero Levi evaluation. The opposite evaluation is nonzero on
some source vector, so irreducibility of the inducing representation
gives a nonzero pairing at some Levi argument. The common quotient
coefficient transfer supplies a test vector in the second induction.
Surjectivity of its quotient map supplies a source vector with the
same quotient image. The two induced coefficients agree, and the
leading coefficient formula gives both limits.
