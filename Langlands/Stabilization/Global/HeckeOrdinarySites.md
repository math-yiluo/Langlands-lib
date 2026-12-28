# Ordinary spectral sources and the proper part of the discrete formula

Arthur, *The Endoscopic Classification of Representations*, §3.2, p. 134,
defines the quasisplit stable distribution by the difference following
(3.2.3). Each proper term evaluates the stable distribution of the
endoscopic group on a transfer. `HeckeOrdinarySitesStatement` compares
that recursion with the subtraction of spectral rows on adelic tests.
It is a conditional comparison for the quasisplit sites of an ordinary
diagram.

## Spectra on links

`Node` supplies one invariant spectrum at each quasisplit site, with
norms, coefficients, semi-finiteness, a stability structure and a
projection of adelic tests to the Hecke space. It includes the dictionary
for every nonnegative radius, the reductive and diagonal Cartan
hypotheses for coefficient comparison and eventual agreement with the
geometric level lists. `Data` supplies the orbital transfer tests and
spectral transfer rows along each proper link. The spectrum on the
endoscopic side of both transfers is the one at the next site.

Write $d_i$ for the invariant coefficients at a site $i$. For each outgoing
class $c$ let $R_{ic}$ be the total row of transferred coefficients.
`Data.coeff` is the function

$$a_i = d_i - \sum_c w_{ic} R_{ic},$$

where `weightedFamily` takes the sum pointwise using `tsum` and $w_{ic}$
is the MW weight of the realized ordinary datum. `HeckeOrdinaryFamily.weight`
identifies it with the corresponding Hecke coefficient under the matrix
hypotheses. The rows determine this expression before constructing any
`DiscreteSource`. For a link from $i$ to $j$, `source` uses $a_j$ on the
spectrum at $j$. The resulting `system` has stable coefficients $a_i$ by
definition. This construction does not prove that the supplied spectral
rows have the required trace identities.

## Orbital comparison and traces

`Data.Hypotheses` assumes the spectral family inputs, including stability
and semi-finiteness on the lower spectra, transfer of character sums,
support and bounds. It also assumes preservation of imaginary sizes and
`Coordinates` on each link. The last condition identifies each Hecke
orbital evaluation after projection with the product of local matching
rows on the source and of stable orbital integrals on the target.
The two products use the same strongly regular rows and almost all
target reference values are one at each evaluation.

`Hypotheses.linked` applies `Points.source_eq` and `Points.target_eq` to
obtain a common linear evaluation on the stable quotient. Reading the
actual test at the next site gives the required equality of spectral
evaluations, including the stable coefficients. This proves `Linked`
without assuming realization of all patterns of regular rows.

For the remaining conclusions `D.Inputs` includes the ordinary transfer
realization, zero shifts, trace expansions, lower nullity and stability
of the quasisplit residuals. `AtLink` applies to any globally matching
pair of adelic tests. Their projections match. For every $t\geq 0$ the
ordinary transferred term equals the trace on the radius shell at the
next site with coefficients $a_j$. The sum of those terms over the
nonnegative radii equals `TransferTests.transfer` on the original test.
The proof uses `heckeProper` for the projected match, `Linked.stable` for
the shell and its sum, and `adelicTransferTrace` for the last evaluation.

Finally, given height coordinates and `HeightRead`, every Hecke test has
a compact lift. Every such lift satisfies `OnProjection`, including the
radius values and sums for the invariant and stable traces. Subtraction
of those two sums gives the sum over radii of `A.proper` on the extended
Hecke test, with total the distribution of the ordinary endoscopic family
on the lift. This argument needs no interchange of the sum over classes
with the sum over radii.
