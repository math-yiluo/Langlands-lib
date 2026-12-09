# A compact basis adapted to the Iwasawa splitting

For Iwasawa coordinates \(d\) and a basis \(b_i\) of their nilpotent
Lie algebra, `CompactRootBasisStatement` gives a basis of the compact
Lie algebra. Its first part commutes with the split subspace. Its
second part consists of the vectors \(b_i-b_i^\dagger\).

The proof uses the decomposition of the Lie algebra into the positive
eigenspaces of the regular direction, its zero eigenspace and the
images of the positive eigenspaces under \(\dagger\). The involution
interchanges the positive and negative eigenspaces. Taking skew parts
therefore gives a direct sum of the compact centralizer and the image
of \(Y\mapsto Y-Y^\dagger\) on the positive eigenspaces. Transporting
the product basis across this direct sum gives the result. This uses
the Cartan involution and the restricted root decomposition in Wallach,
*Real Reductive Groups I*, §§2.1.4 and 2.1.6.
