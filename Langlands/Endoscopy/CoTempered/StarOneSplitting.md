# Testing one splitting of an induced representation

`StarOneSplittingStatement` is an internal reduction for the distinguished action in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §6, in particular the use of Corollary 6.5.2 for the scalar relation of Theorem 1.10.5(2).

Fix a presentation of a key with multiplicity-free target packet and the operators for that presentation. For two systems of counts with splittings into the indicated irreducibles, `Distinguished` for the first implies `Distinguished` for the second. The matching with the target packet can change with the counts. The two splittings use the same actual induction and flip above each inducing occurrence.

Here `Distinguished` asserts that for each inducing occurrence there is a summand on whose inclusion the flip acts by the prescribed pairing. The conclusion does not require a preferred decomposition, the one-block hypothesis or the pairing restriction in `Realizes`.
