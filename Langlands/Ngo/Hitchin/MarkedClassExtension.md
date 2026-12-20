# Extension of the component formula at a marked point

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3
(pp. 72–73), computes the duals of the component groups for the neutral
centralizer model and the full model. The following comparison explains
how to use a single marked cocharacter calculation for both groups.

Fix a field-valued parameter, a mark and lifts to the two covers.
`ComputesMarkedClasses` says that for every framed modification square,
every transition with the specified character values for a cocharacter
$\nu$, and every torsor obtained by this modification, the component
of the torsor is $q(\nu)$. Here $q$ can be any function. This condition
isolates the geometric part of `SinglePicardFormula`.

For a homomorphism of smooth affine commutative group schemes,
`class_map_modification` extends the trivializations of the source torsor
to its extension of structure group. Equivariance gives the image transition.
Uniqueness of gluing identifies the extension with any torsor having this
transition. For compatible torus charts the character evaluations determine
the transition uniquely. Consequently `ComputesMarkedClasses.extend`
applies to *every* modification in the target. Its proof constructs a
source transition and a source torsor on the same square, then uses
`class_map_modification`.

In `markedPicardFormulas` the source component group is identified with
monodromy coinvariants by an additive equivalence $E$. Assume the marked
classes agree with the quotient map followed by $E^{-1}$. The dual image
for this projection consists of the fixed characters. If the composite
with extension of structure group is surjective with dual image $U$, the
two `SinglePicardFormula` conclusions follow, with the target first.
`NeutralKernel.Support.cameralDualImage` supplies the assertion about
the composite under its local comparison hypotheses. The equivalence
$E$, the marked class calculation and the local comparison remain inputs
to this application. The dual images here are sets of field-valued characters.
