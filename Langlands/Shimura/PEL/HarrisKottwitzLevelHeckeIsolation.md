# Finite Hecke isolation for Harris traces

`HarrisHilbertSpectrum.finiteTypeIndices` selects the dual-infinitesimal-character
columns whose scale-twisted finite factor is equivalent to the chosen
representation \(\pi\).

`exists_traces_sum_eq_finiteTypeIndices` compares two centrally covariant real
tests with equal stable orbital integrals at density scale one. It requires the
division and Harris rank hypotheses and the covolume, order independence and
rational conjugate representative statements used in the geometric comparison.
The finite Haar measure is bi-invariant with volume one at the compact open
level \(K\), and the product measure on the adelic group modulo the positive
split centre has nonzero density relative to the canonical Haar measure. The
representation \(\pi\) is irreducible admissible with nonzero \(K\)-fixed space.
Both tests have trace zero on every real representation in universe zero with
full central character \(\chi^{-1}\) and outside the dual infinitesimal character.
The theorem gives the two real trace values on every dual-character column and
equality of their sums over `finiteTypeIndices`.

The proof uses the finite expansion with one family of columns for both tests.
The nonzero \(K\)-fixed space of \(\pi\) is a simple Hecke module. A cyclic lift
is Hecke-linear modulo the annihilator of the finite family of level spaces.
It gives a Hecke element of trace one on the fixed space of \(\pi\), using a
rank-one operator there. On a nonisomorphic fixed space, evaluation of the
lift is a Hecke intertwiner from the fixed space of \(\pi\), so Schur's lemma
gives zero. Equivalence of the nonzero fixed spaces determines equivalence
of the irreducible smooth finite factors. The geometric comparison equates
the compact traces for this shared Hecke element, and its traces on the level
spaces restrict the spectral sums to the chosen finite type.

This is the Hecke isolation in Kottwitz, *On the λ-adic representations
associated to some simple Shimura varieties*, Invent. Math. 108 (1992), §4,
equation (4.1) and proof of Lemma 4.2, pp. 660–661.
