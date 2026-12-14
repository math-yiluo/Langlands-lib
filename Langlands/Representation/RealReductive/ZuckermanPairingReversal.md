# Argument reversal and conjugate pairs

For the exterior pairing on families of cochains, multiply the first argument in each degree $n$ by the sign of reversal, $(-1)^{n(n-1)/2}$. The sign is defined recursively, so insertion moves through reversal at the cost of the parity operator. Write $Q_l$ for the real diagonal of this modified pairing evaluated on the list $l$.

Suppose $X,Y$ are exchanged by the conjugation on arguments, and write $D=\iota_Y\iota_X$. Expanding both insertions, anticommuting them and using the reversal rule gives

$$
Q_{X::Y::l}(f)=Q_l(\iota_X f)-Q_l(\iota_Y f)+
\tfrac12\bigl(Q_l(f-Df)-Q_l(f+Df)\bigr).
$$

The proof uses sesquilinearity to expand the difference and requires no symmetry assumption on the coefficient pairing. This identity separates the two single contractions from the mixed terms for a pair of opposite compact roots.

`VanishesOn` recursively tests whether every evaluation on an ordered sublist is zero. It is closed under linear combinations and insertion of any entry of the list, by anticommutation and the square-zero identity. If the family is horizontal for a subalgebra and the list spans modulo that subalgebra, vanishing on these sublists implies vanishing in every degree. The proof extends insertion to arbitrary vectors by linearity and then inducts on the degree.
