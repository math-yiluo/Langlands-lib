# Proof of semistability from the geometric closed fibre

`regularModelSemistableClosedFibre` proves
`RegularModelSemistableClosedFibreStatement`. The forward implication
evaluates the fibre conditions at the closed point. For the reverse
implication, the model supplies properness and flatness. A point of the
spectrum of the discrete valuation ring is either the closed point or
the generic point.

At the generic point, `fractionFieldGenericPointIso` identifies the
spectrum of the specified fraction field with the spectrum of the
scheme residue field. The geometric point map, after this identification,
factors through the fraction field. The proof lifts the projections of
the geometric fibre through the model square and cancels that square
to identify the geometric fibre as a pullback of the curve over the
fraction field.

Smoothness of relative dimension one passes through the pullback.
Smoothness gives reducedness over the field and formal smoothness at
every stalk. The generic curve's geometric connectedness gives
connectedness of the pullback, and the smooth relative dimension gives
the required Krull dimension. At the closed point the proof applies
the supplied fibre conditions.

`regularModelSemistable_of_quotientResidueField` uses the algebraic
closure of the quotient residue field. The residue-field spectrum
isomorphism over the base supplies a field embedding from that
algebraic closure to the algebraic closure of the scheme residue
field. The proof pastes the closed-fibre square with the coefficient
extension square, then cancels the resulting square to express the
canonical geometric fibre as a further base change. It applies
`isSemistableCurveOverField_of_isPullback` to transport the conditions.

The geometric fibre conditions correspond to *Algebraic Curves*,
Stacks Project version `ed88ff78`, literature ID
`stacks-project-ed88ff78-algebraic-curves`, SHA-256
`c4e3d4c0fc533a3d46ce07c1bd6ec49f03e02c131da30ed275ada4bc9f82c030`,
Lemma 20.1 (tag 0C59, p. 49). The model square and the nodal model
condition are in *Semistable Reduction*, version `ed88ff78`, literature
ID `stacks-project-ed88ff78-semistable-reduction`, SHA-256
`4e0302b02650015a5dae9fb1abb49656feb41326a66294098daecc736ea87b0c`,
Section 8 (tag 0C2R, p. 33) and Lemma 14.5, condition (3)
(tag 0CDG, pp. 53–54).
