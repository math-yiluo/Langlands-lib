# The spectral multiplier on the generating coset

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix
E.4–E.5, pp. 199–201, use both distributions and sums of regular twisted
characters. The first comparison of E.5 changes the principal embedding.
`SpectralMultiplierStatement` isolates the spectral change on p. 201 and
spells out the analytic inputs for passing between the two formulations.
`RegularComparisonStatement` is a separate uniqueness target used in this
passage. Both are propositions to prove.

## Coordinates and tests

Write \(G\) and \(D\) for the groups of local points and identify the coset
with \(G\) by \(\delta\mapsto\delta\rtimes a\). The generator \(a\) acts
by \(\theta\) in the faithful cyclic action `GeneratesTwist`. Use one Haar
measure \(\mu\) in these coordinates. The continuous quotient map \(q\)
and character \(\chi_D\) give
\[
 m(\delta)=\chi_D(q(\delta)),\qquad (M f)(\delta)=m(\delta)f(\delta).
\]
The input `h` is invariance of this character under the whole cyclic action,
as in `SpectralCharacter`. Its extension `cosetCharacter` takes value one
on the component group.

`CosetSmoothness.tests` uses the full space of smooth compactly supported
complex functions in a finite-dimensional boundaryless real manifold model
at archimedean places, and the compactly supported locally constant functions
on a totally disconnected group at finite places. The caller supplies the
model and smoothness or local constancy of \(m\). The linear endomorphism
`CosetSmoothness.multiply` and its evaluation lemma are implemented. The
product is smooth by smooth complex multiplication, or locally constant by
composition of two locally constant functions. Compact support follows from
that of \(f\), and the two linearity identities hold pointwise.

## Integrated traces

Use the finite types of \(\theta\)-stable members of the old and new packets.
The equivalence \(E\) between them is the reindexing from
`SpectralPacketStatement`. The extensions \(P_k,Q_j\) restrict to the
specified continuous Hilbert representations. For each old index \(k\),
assume a bounded linear equivalence with bounded inverse identifying
\(Q_{E k}\) with \(P_k\) tensored by `cosetCharacter`. This is the extension
comparison targeted by `SpectralNormalizationStatement`.

`HasCosetTraceSum` sums one `HasTwistedTraceOn` value per index. For example,
the old value at \(f\) uses the trace of the operator given vectorwise by
\[
 x\longmapsto\int_G f(\delta)\,\pi_k(\delta)P_k(1\rtimes a)x\,d\mu(\delta).
\]
The subgroup argument is the full subgroup, with the measure pulled back
along its subtype inclusion. Trace class is required of the integrated
operator. There is no trace taken at an individual group element.

For each \(k,f\) assume `HasTraceOn` for the ordinary old action at \(M f\)
with some trace. The first conclusion gives a unique old twisted sum at
\(M f\) and says that a scalar is the new twisted sum at \(f\) exactly when
it is this old sum. To derive this, apply
`Langlands.RealReductive.cosetTraceTwist` to each pair. The normal factor
of the character gives \(M f\), and the component factor is one. This step
needs no unitary hypothesis. Vectorwise integration determines each operator
uniquely, hence determines its trace. Reindex the finite sum by \(E\).

## Regular values

`RepresentsCosetTrace` requires a locally integrable density \(\Theta\),
regular on the specified open set \(U\), whose pairings
\(\int f\Theta\,d\mu\) exist and give the integrated twisted traces for
all tests. In the application take \(U\) to be the open regular locus in
coset coordinates and supply these representatives on both sides.
The second conclusion asserts almost-everywhere equality of
\(\Theta'_{E k}\) and \(m\Theta_k\) on \(G\). At every \(\delta\in U\) it gives
\[
 \Theta'_{E k}(\delta)=m(\delta)\Theta_k(\delta),\qquad
 \sum_j\Theta'_j(\delta)=m(\delta)\sum_k\Theta_k(\delta).
\]

Indeed the individual trace comparison gives equal test pairings with
\(\Theta'_{E k}\) and \(m\Theta_k\). Multiplication by the continuous \(m\)
preserves local integrability, and the assumed smoothness preserves the
required regularity. `RegularComparisonStatement` asks for uniqueness
almost everywhere from equality on the full test space, and equality on
any open set where both densities are continuous in the archimedean case
or locally constant in the nonarchimedean case. For the latter implication
a discrepancy would persist on a nonempty open set of positive Haar measure.
Reindexing then gives the displayed sum. No assumption on the measure of the
complement of \(U\) is needed for this direction. Establishing trace class,
constructing the regular representatives and matching Weyl integrations
are separate from this multiplier formula.
