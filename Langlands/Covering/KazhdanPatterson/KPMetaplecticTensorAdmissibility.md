# Admissibility of metaplectic tensor products

Let \(F\) be a nonarchimedean local field and \(e\) a natural number whose
image in \(F\) is nonzero. Use the local splitting topologies on the
covers. The preimage of the determinant-\(e\)-power subgroup in each
twisted block cover is open.

For the tensor assertions, use the data of `GenuineMetaplecticTensorProduct`,
including a nonempty block shape, a coefficient group killed by \(e\), the
block and ambient cocycles with their comparison, and a faithful complex
coefficient character. Suppose each genuine smooth block factor is
admissible. Its restriction to the open power preimage is admissible, so the
finite external tensor of the restrictions is admissible. It descends
through the open surjection from the product of those preimages to the
determinant-power subgroup of the covered Levi.

A witness to `IsGenuineMetaplecticTensorProduct` is irreducible and
admits a nonzero map from the restricted block tensor to its restriction
to the determinant-power subgroup of the covered Levi. This subgroup has
finite index by the hypothesis on \(e\). Frobenius reciprocity and
irreducibility give a surjection from compact induction of the restricted
block tensor to the witness. The coset space is compact, so the full smooth
induction is admissible. Its compactly supported subrepresentation and the
resulting quotient are admissible as well.

The tensor in Kaplan, Lapid, and Zou, §4.2 (4.8), is defined by a
Lagrangian equivalence. Proposition 3.19 (3.20) and Proposition 3.10(3)
identify a common summand in the restrictions via the power-subgroup
comparison of §4.2. Projection onto that summand and inclusion into the
restricted witness give the nonzero map used here. [Kaplan, Lapid, and Zou](https://doi.org/10.1090/ert/659)
