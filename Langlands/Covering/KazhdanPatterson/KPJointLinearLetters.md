# Expanding ordinary moments in the spherical corner

`jointLetterTest` chooses a standard spherical Hecke generator or its
adjoint according to the Boolean part of a letter. For rank two the last
generator $D$ satisfies $D D^*=1$ by `standardHeckeLast_mul_star` in
`UnramifiedBaseChangeAdjoint` and `standardHeckeElement_zero`. Thus
$D^*$ is the inverse of the unit given by `standardHeckeElement_last_isUnit`.
Writing $H_1$ for the first standard generator and $q$ for the residue
cardinality, `ordinaryTest_letters` gives
$$
   \operatorname{ordinaryTest}(m,k) = (q^{-1/2})^m H_1^m D_k^{|k|},
   \qquad D_k=\begin{cases}D^*& k<0,\\ D& k\ge 0.\end{cases}
$$

`ordinaryProduct_letters` transfers the identity to products of operators
in a complex algebra. It assumes multiplicativity and compatibility with
scalar multiplication at each place. The local units fix the operator
$T$ by left multiplication and commute with all operators at other places.
These hypotheses allow the spherical unit to be a proper projection.
Induction on a suffix of the list shows that every unit still fixes the
suffix product times $T$, by commutation at distinct places and the local
unit law at repeated places. This permits removing the unit introduced
by the zero power. Expanding both powers then gives exactly `tameLetters`
in list order and the scalar `tameScale` of `KPRankTwoTameWords` with the
canonical local residue cardinalities.
