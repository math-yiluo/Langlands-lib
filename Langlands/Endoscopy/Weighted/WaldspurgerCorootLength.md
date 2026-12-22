# Coroot square lengths under Waldspurger's prime condition

Let \(P\) be a reduced root datum indexed by a finite type, with character lattice \(M\) free of
finite rank at most \(N_{\max}\) (`Nmax`) and cocharacter lattice \(N\). The square length of a coroot is
\((\alpha^\vee,\alpha^\vee)=\sum_\beta\langle\beta,\alpha^\vee\rangle^2\) (`P.CorootForm`).

- `not_dvd_corootForm_coroot`: if `WaldspurgerGood Nmax p`, then \(p\) does not divide
  \((\alpha^\vee,\alpha^\vee)\) for any root \(\alpha\).
- `intCast_corootForm_coroot_ne_zero`: if `WaldspurgerGood Nmax (ringChar k)` for a field \(k\),
  then \((\alpha^\vee,\alpha^\vee)\) is nonzero in \(k\).

## Proof

The perfect pairing of \(P\) identifies \(N\) with the dual of \(M\), so \(N\) is free of the
same finite rank (`Module.finrank_of_isPerfPair`). The dual root datum `P.flip` is reduced and has
character lattice \(N\); coordinates \(N\cong\mathbb Z^{\operatorname{rk}N}\) from a basis
(`Module.finBasis`) and the Coxeter test `ContractedAdNilpotence.three_mul_coxeterBound_lt`
give \(3(h_c-1)<p\) for every base \(c\) of `P.flip`. The prime \(p\) is the first component of
`WaldspurgerGood Nmax p`, and `CorootLengthPrime.not_dvd_corootForm_coroot` turns the Coxeter bounds
into the non-divisibility. In a field of characteristic \(p\), an integer vanishes exactly when
\(p\) divides it (`CharP.intCast_eq_zero_iff`), which gives the second statement.
