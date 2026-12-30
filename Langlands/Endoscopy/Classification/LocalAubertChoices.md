# Further ordered choices on the co-tempered packet table

This is an internal specialization of the argument of AGIKMS,
arXiv:2410.13504v3, Theorem 5.4.1 (pp. 102–103), with the choices of
§1.6 and Remark 1.6.1 (pp. 21–22). Each pair of twisting characters
comes with its own induced embedding and matching relation. A proof of
independence with respect to the matching tests for a fixed pair does
not address a change of twisting characters.

## What changes when packets are installed

`AubertFamily.extendChoice` is an equivalence of the ordered choices
available before and after installation. Both maps retain the two
keys, factor parameters, twists, induced embedding and its certification.
The principal match and the conjunction of full support and ordered
match are definitionally unchanged. This applies to every table choice.
It does not assert that the packets at the two keys have stayed the
same. At a tempered parameter the factors are tempered, so
`temperedPointECR2_iff` uses `endoscopic_eq` and `extend_tempered` to
recover exactly the original point identity.

## Applying the ordered cut calculation again

`assigned_geometry` extracts a geometric realization at the given
co-tempered parameter on `E = L.extend F R`. It uses Hypothesis 5.1.1
on the initial system, the reference tests there and the two cut
reductions on the geometry of the extension. The reference comparison
on the overlap identifies the installed packets with the prescribed
ones. The geometric operators on this same table supply
`TrivialEndpoint`, including the split zero-dimensional group.

For transfers `D` on that table, `GeometricData.OrderedInput` requires
ordered data in row coordinates for the same models and the point ECR2
at the exchanged tempered parameter. `orderedInput_self` gives this
for the distinguished transfers. `orderedInput_of_start` lets the
tempered input for further choices be supplied on the initial table.

`ordered_for` runs `endoscopic_of_ordered` in a system with the specified
transfers at the relevant extension and all packet assignments fixed.
It applies `localIndex` with the geometric endpoint at the tempered
input and the co-tempered output. The sign and virtual character
identities of the original geometry convert the ordered comparison to
row ECR2. The point virtual comparison retains both ordered side sums.
Finally `ordered_agree` compares products for two such systems using the
same full test and the same ambient point distribution. Each product
uses its own pair of connected tests.

These implications are conditional on the table matching relations.
Applying them to prescribed orbital data also requires charts realizing
the normalized matches and coverage of those data by the available
choices with ordered inputs. No existence of a matching pure tensor for
an arbitrary full test is required or proved here.
