# The split and zero Levi groups of a parabolic refinement

Let \(P\) be a parabolic pair of \(G\) and \(Q\) a parabolic pair of \(M_P\).
In the refinement of \(P\) by \(Q\), the split group is the product
\(A_Q A_P\) and the zero Levi group is \(M_Q\) embedded in \(G\).
These identifications are used in normalized induction in stages as in
Knapp, *Representation Theory of Semisimple Groups* (1986), Chapter VII,
§2, equation (7.5).

`ParabolicPair.coe_refinement_splitPartExp` is exponentiation of the sum
of two commuting split elements. `ParabolicPair.refinement_splitSubgroup`
uses the split linear equivalence to turn this identity into equality
of subgroups as sets.

The full Levi of the refinement centralizes both split components.
Projecting its elements to the \(M_P\)-factor of \(Z_G(A_P)=M_P A_P\)
gives a continuous homomorphism to \(Z_{M_P}(A_Q)\), since the removed
factor in \(A_P\) centralizes \(\mathfrak a_Q\). Restricting the characters
from \(Z_G(A_P)\) to the refined Levi puts its zero Levi inside \(M_P\).
Pulling the characters of \(Z_{M_P}(A_Q)\) back along the projection then
gives the square-one character condition defining \(M_Q\). The reverse
implication follows by restricting characters along the inclusion of
\(Z_{M_P}(A_Q)\) into the refined Levi. `ParabolicPair.refinementZeroLeviEquiv`
is the resulting group equivalence on all real points.
