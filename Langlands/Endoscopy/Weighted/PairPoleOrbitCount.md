# Counting the distinguished class by simple-pole residues

In the one-dimensional case of Halleck-Dubé, Lemma 16.21, pp. 159–160,
consider the positions of the distinguished class \(o\) for a normalized
family. Assume pole coordinates, unramified toral coordinates and
valuation one at the exceptional root. Let \(r\) be any function on
simple-pole parameters satisfying
\[
 r(s)=r(t) \quad\Longleftrightarrow\quad v(t-s)\geq 0.
\]
`poleResidues` is the image under \(r\) of `fixedPoles`, the parameters
whose lower root elements belong to the positions at \(o\).
`count_distinguished` proves
\[
 \operatorname{baseCosetCount}(o)=
 {\bf 1}_{o\in\operatorname{torusSupport}}+
 \#\operatorname{poleResidues}(r).
\]
The sum uses extended natural numbers and is then cast to extended
nonnegative reals. This formula does not require finiteness of the image
or compute its cardinality.

The proof of `residue_representatives` indexes the representatives by a
disjoint sum. The first summand has one element if a torus position
exists and is empty otherwise. A chosen torus position covers all torus
positions by `torus_cover`. For each value in the second summand, choose
a fixed pole realizing it. The decomposition `cases_of_mem` and the
removal of the torus factor by `normalize_lower` reduce coverage of
the other positions to `lower_fibre` and the condition on \(r\).

The two kinds of representatives are disjoint even after translation,
by `lower_disjoint` and torus membership of the translations. Two lower
representatives equivalent under translation and right multiplication
by integral points have equal residues by `lower_separate`. This proves
separation. Applying `PairPositions.count` and counting the disjoint
sum gives the formula.
