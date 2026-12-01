# Mackey constituents of a relative reciprocity induction

For number fields \(F\subset E,D\subset L\) with \(L/F\) Galois, the
relative Weil inclusions identify \(W_{L/E}\) and \(W_{L/D}\) with
subgroups of \(W_{L/F}\). `mackeyReciprocityConstituent` induces the
conjugate of the line attached to a Hecke character of \(D\) from its
restriction to the corresponding intersection. It then pulls the result
back to the actual group \(W_{L/E}\).

`exists_mackey_reciprocity_decomposition` enumerates the double cosets by
a finite type `Fin k`. The equivariant equivalence of Mackey function
spaces gives the direct sum on that enumeration. Relative regularity over
the totally complex field \(F\) gives the exact stabilizer on idele
classes of \(L\), so every Mackey term is irreducible. Unitarity follows
from the norm-one character, finite-index induction and restriction.

The group decomposition is Mackey's restriction formula (Serre 1977,
§7.3, Proposition 22). The irreducibility argument uses Harris (1998),
Definition 2.3, through the exact stabilizer of the character on the
normal subgroup \(C_L\) in the reciprocity induction of Henniart (2000),
§3.4.
