# Matching from the local operators on separated tests

This is a derived reduction for Arthur, §1.5, Theorem 1.5.2 and
(1.5.3)–(1.5.5), and Mok, §2.5, Theorem 2.5.2 and (2.5.1)–(2.5.8).
It relates a transfer identity on separated generators to the joint
comparison of `JointMatches` at a radius $t$ and a class $c$ of a label
map $q$.

## Transfer input

For every generator of each member of a `SliceFamily`,
`OccurrenceModel.SliceIdentity` asks for a matching lift and one separated
presentation compatible with the prescribed local Haar measures. Write
$S$ for the member's finite level and $T$ for its union with the infinite
places. If $f_v$ are the resulting tests, the weighted sum on the lift
must equal the sum of two quantities.

* Apply `projectedTrace` with the given copy type and component character
  to the function
  $$s\longmapsto\prod_{v\in T}\sum_i
  \langle\operatorname{loc}_v(s),i\rangle\,
  \operatorname{tr}(P_{v,i}(f_v)).$$
  Here $i$ runs over local occurrences and the trace uses the integrated
  action of `AdmissibleFactors` with the given measures.
* Add `Selected.proper`, the Hecke Levi remainder on the same test at
  the same level and fibre. Its definition is independent of the displayed
  product.

## Matching conclusion

`SliceMatchesStatement` assumes an affine, locally finite type Hecke stage
over a number field, ordinary `HeckeDiscrete` data, a spectral frame,
characters and fullness at all levels, and a counted discrete spectrum
for the canonical right action. It assumes an ordinary Hecke Levi family
with subsingleton height space and the indicated finiteness conditions,
both expansion identities, the class identity and admissibility of the
Hecke system, level coverage and local involutions. The structural results
in the initial implications include `JointMatchesStatement` and the slice
and Hecke results used to supply its inputs.

Fix an occurrence model, local admissible actions, compatible measures and
a slice family with the same initial finite set. Assume realization of the
model's actions by these local factors, the radius identity at the levels
of the family and `SliceIdentity`. At each finite place outside the initial
set assume a unique distinguished occurrence and trivial pairing for every
distinguished occurrence. The conclusion is `OccurrenceModel.Matches`
for this model and the original weighted comparison data. The transfer
identity, the realization hypothesis and the correct copy count for a
specific parameter are separate mathematical inputs. This statement
does not by itself classify the spectrum.
