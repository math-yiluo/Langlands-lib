# The discriminant field and its diagram character

`EvenDiscriminantStatement` identifies the character entering the p-adic splitting data with the discriminant character in the even orthogonal parameter. This gives a common character for the rank-one constants and the determinant calculation in AGIKMS v3, Appendix A.6, Lemma A.6.1, used in Proposition 1.7.2. The archimedean case is separate.

Fix a p-adic field $F$, $d\in F^\times$, a square root $z$ of $d$ in the chosen algebraic closure, and an additive character at the bottom of the tower. `Splitting.ForDiscriminant` prescribes the split datum for square $d$ and a quadratic splitting over the actual subfield $F(z)$ otherwise. Such a splitting exists.

For any optional quadratic character satisfying `IsDiscriminantCharacter` and any such splitting, the splitting is split exactly for square $d$. Its sign on each bottom Weil element equals the given character on the underlying element of $W_F$, with the absent character interpreted as trivial. The two square roots have the same stabilizer, so the witness in the character predicate need not be the chosen $z$.
