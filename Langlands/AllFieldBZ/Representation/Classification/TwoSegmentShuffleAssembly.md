# Composition factors of the uniform Jacquet module

The starting class equalities identify the ranks of both segments with the
common cuspidal rank \(r\), so the two inducing blocks have sizes \(m_0 r\) and
\(m_1 r\). `shuffleJacquet_of_pieces` applies `padicGeometricLemma` over the
local field package and evaluates the filtration at the external tensor of
the two actual inducing blocks. Its grades are indexed by the minimal
representatives for the two-block source and the uniform target Levi.

If a source refinement has a piece of size indivisible by \(r\), the
corresponding segment's normalized Jacquet module for that refinement
vanishes. `segmentJacquet_subsingleton_of_not_dvd` views the socle as a
subquotient of the increasing product of its supercuspidal factors. The
quasicuspidal clause of `glCuspidalTensor` and the subquotient vanishing theorem
`uniformJacquetVanishing` give the vanishing. `refinedJacquet_external_subsingleton`
and `geometricPiece_subsingleton` pass the vanishing from the segment's Jacquet
module to the entire geometric piece. `ObjectRepFiltration.zeroFactorDeletionTheorem`
deletes the resulting zero grades.

`divisibleEquivShuffles` identifies the retained representatives with the
\(m_0\)-element subsets of the \(m_0+m_1\) target block positions. The
identification `surviving_piece_equiv` supplies the shuffle tensor for each
of those grades. The irreducibility clause of `glCuspidalTensor` makes every
shuffle tensor irreducible. `finiteFamilyFiltrationMultiplicity` then gives the
composition length by counting the subset indices and the Jordan–Hölder
multiplicity by counting the indices whose representations are equivalent to
the given irreducible. `card_shuffles` computes the first count as
\(\binom{m_0+m_1}{m_0}\).

The filtration and its coordinates follow Bernstein–Zelevinsky (1977), §2.12,
p. 448, and Zelevinsky (1980), §1.6, pp. 171–172. The equivalence of the
surviving grades uses the single-segment formula of Zelevinsky (1980), §3.1,
p. 180.
