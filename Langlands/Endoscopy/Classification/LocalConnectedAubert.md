# Aubert characters on connected local groups

`LocalGroup.ConnectedSystem` packages a finite ordered set $S$ of simple roots, actual standard parabolic, Levi and unipotent subgroups of the group of local points, and the hypotheses and connected results needed by the packet construction. The distinguished subgroup is required to be the whole group. The representation carriers are in the maximum of the group, root and auxiliary universes. All induction and Jacquet modules use the same decompositions and normalizations as `Aubert.General.alternatingOperator`.

This is an internal application of the connected class formula and irreducibility in `SharpConsequenceStatements` (Aubert, Corollaire 3.9), cuspidal series existence, involutivity in the exact finite-length Grothendieck group and admissibility in finite length. These are fields of the system. The sign convention and intended use are those of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §§4.4 and 5.4, pp. 88–89 and 102–103.

`support` chooses a cuspidal series $I$ for the selected representative $E$ of each admissible irreducible label. `terminal` is `StandardComplex.sharpObject` at that index. It is irreducible by `simple` and admissible by `adm`. The cuspidal series gives membership in the support category by reflexivity of association, so `op_class` gives
$$
  D[E]=(-1)^{|I|}[E^\sharp].
$$
An isomorphism of two terminal objects implies that the two images under $D$ are equal up to sign even if the chosen indices differ. Since $D^2=1$, the original classes are also equal up to sign. `ofRepresentation_ne_neg_irreducible` rules out a negative class. The remaining equality gives an equivalence of the original irreducibles by `ofRepresentation_eq_irreducible_iff`, hence equality of labels. This proves `separates` without a choice of common support index.

For a natural number $z$, set $d(I)=z+(|S|-|I|)$. The intended specialization uses the split-center dimension of the ambient group for $z$ and the usual dimension formula $\dim A_{M_I}=d(I)$. This module computes with the displayed exponent for every $z$ and does not prove that geometric dimension formula. `inner` is the sum over **all** subsets $I$ of the actual distribution characters of $i_I r_I E$, weighted by $(-1)^{d(I)}$. The outer distribution is zero.

For a regular Haar measure, `inner_eq` applies `Character.exactK0DistributionCharacter` to `alternatingOperator_ofRepresentation`. Multiplication by $(-1)^{z+|S|}$ converts each term's sign, since $z+|S|+|I|$ and $d(I)$ have the same parity. Applying the same conversion to `op_class` gives the signed terminal character on every test. The other component has only the zero test, so `Computes.of_connected` completes `computes` for the smooth models `models z`.
