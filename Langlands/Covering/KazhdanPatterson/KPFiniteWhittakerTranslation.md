# Finite right translations of Whittaker coefficients

For the finite translations in the proof of Kazhdan and Patterson's Theorem
II.3.1 (*Metaplectic forms*, pp. 130–131), a right translate of a flat family
has a finite expansion with exponential coefficients indexed by the possible
height increments (`exists_flatBorelFamily_finiteRightTranslation`). Each
base section in the expansion has the same complex factors with a translated
and multiplied finite factor. The operation also preserves extensions of the
finite factor by other complex flat families.

`exists_kpFiniteWhittakerRightTranslation` sums this expansion over the
rational Borel cosets using absolute convergence, and applies the linear
Whittaker coefficient on continuous rationally invariant functions. Right
translation moves from the section to the evaluation point. At parameter
zero each exponential is one, so the corresponding identity for the
residue uses the linearity and right equivariance of the residue on the
section space.
