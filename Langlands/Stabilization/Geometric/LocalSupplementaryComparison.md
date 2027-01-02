# Supplementary values from a corrected comparison row

This is a sufficient criterion for the elliptic supplementary construction
of Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
Proposition 3.1(b′) and Corollary 3.2, (3.2′) and (3.9). It gives a
transfer argument using a compact modification on the source Levi as well
as the stable modification on the auxiliary group.

## The source hypothesis

Write \(D\) for `weightedDefect C`. For a strongly ambient-regular
point \(p\), write \(f_p\) for `G.inputAt L p f.val`, the ambient test
at the prescribed height. `SourceCentre.ComparisonCorrection` consists
of an almost compact correction \(\theta\), a row \(c\) satisfying
`Inclusion.CompactRow`, and the identity
\[
  D(\operatorname{ev}_p)(f_p)+\operatorname{ev}_p(\theta(f))=c(f,p).
\]
Only the difference needs such a correction. `of_modification` constructs
it by subtracting two compact rows when `OrdinaryCompactModification`
applies to the invariant integral and **the comparison sum**
`C.E.integral C.stable`. This requires the two row identifications
explicitly. The compactness and the identification of that sum are
independent hypotheses.

Indeed, on transfer of a stable argument of the nonprincipal datum,
`SupplementaryDatum.comparison_and_full` identifies the sum with the
proper ambient contribution \(R\). Under the individual equations of
Arthur, *A stable trace formula I. General expansions*, §6, (6.1)–(6.4),
the full quasi-split integral is \(R+U=I\) there. Hence \(D=R-I=-U\)
on transfer. The vanishing of the full difference on these arguments
(III, §7, proof of Corollary 7.4) does not give the hypothesis on \(D\).

## Proof

`regularData` subtracts the central law for the correction from that
for the compact row. In `realization`, the paired expansions, prior
induction and development hypotheses, regular equisingularity and
the top term conditions on the parabolic null space give ordinary germs
at every source centre by `ordinary_germs_of_rows`. Together with
surjectivity of the central lift these permit `existsUnique_projected`
to interpolate the projected defect, with the given correction. The
empty family of source Levi subgroups imposes no vanishing. This gives a
unique orbital map and existence of compact representatives, including
the pairing identity at singular arguments.

`SupplementaryDatum.elliptic_formula_of_comparison` transfers the
negative of this map by `representatives_of_comparison`. At the height
of any auxiliary class the resulting representative gives both the
singular values and a regular germ by `HasHeightRepresentatives.localize`.
Consequently there is no extra condition on limits of occupied source
parameters. On the dense matching locus, central compatibility and the
source central law give membership of the stable correction in the
space with full auxiliary character by `theta_mem_of_transfer`.
`elliptic_formula_of_local` now uses the auxiliary height comparison,
compact row, lower placements and individual descent data. It proves
ellipticity of the localization and constructs `Corrected` for the
supplied family of auxiliary Levi subgroups. Vanishing on induced
arguments is asserted for that family. Applying this with all required
proper Levi subgroups requires the corresponding descent data.
