# Maximal commutator rank at the opposite unit shift

Let $F$ be a complete nontrivially normed field of characteristic zero and
$E$ a nontrivially normed field with a finite-dimensional normed $F$-algebra
structure. Fix an involutive $F$-automorphism of $E$ and write $S$ for the
signed adjoint in size $n+1$. Let $T$ be a finite-dimensional $F$-vector
space with an injective linear map $i$ into these matrices whose image is
exactly the subspace $S(A)=-A$. Choose $z$ with $i(z)$ equal to the
opposite unit shift.

`SignedRankStatement` says that for every $y\in T$,
$$
\operatorname{rank}_F(w\mapsto [i(y),i(w)])\le
\operatorname{rank}_F(w\mapsto [i(z),i(w)]).
$$
In particular it bounds all the nilpotent commutator ranks used in
`SignedGermData`. The statement concerns the ranks themselves and makes
no assertion of orbit classification or strictness.

This is a linear algebra consequence of the polynomial description of the
centralizer of a shift in `SplitBC.Principal.commute_poly`. Evaluating the
polynomials at nearby skew matrices and projecting to the skew space
preserves independence near the shift. A linear family of commutators
then compares the nearby ranks with the rank at an arbitrary direction.
