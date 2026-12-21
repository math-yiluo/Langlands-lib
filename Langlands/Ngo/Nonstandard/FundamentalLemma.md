# The nonstandard fundamental lemma for Lie algebras

`Langlands.Ngo.NonstandardStatement` states Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), Theorem 1.12.7, p. 25, with the hypotheses in §§1.12.1–6 and the paragraph immediately preceding the theorem.

For every [local pair](LocalPair.md) over the disc of a finite field $k$, take the integral parameter and its image by the paired characteristic isomorphism. Write $a_1,a_2$ for their regular semisimple generic fibers. The prime $\operatorname{char}k$ avoids both character lattice indices and exceeds twice the Coxeter bound on each side. For every pair of [matching Haar measures](CameralCharacters.md) on the two centralizer tori, the assertion is

$$
  SO_{a_1}(\mathbf{1}_{\mathfrak g_1(R)},dt_1)
  = SO_{a_2}(\mathbf{1}_{\mathfrak g_2(R)},dt_2).
$$

Here $R$ is the valuation ring. `MatchedLieIntegrals` uses the stable sums for the adjoint action. The measure on each acting group gives its integral points volume one. The stabilizer measures agree locally through an integral multiple of the rational character comparison with multiplier prime to the residue characteristic, using simultaneous cameral coordinates. This accounts for the use of a single measure symbol in §1.12.7. No additional normalization of the volumes of the two maximal compact subgroups of the stabilizers is imposed.

The proposition quantifies over the local data alone. In particular it requires neither global support hypotheses nor Picard mass presentations. This module states the theorem and does not prove it.
