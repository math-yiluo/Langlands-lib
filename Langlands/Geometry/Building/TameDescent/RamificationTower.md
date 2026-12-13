# The inertia tower and normalized orders

The proof of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Theorem 12.9.2, factors a finite tame Galois extension through its maximal
unramified subextension \(U\). This module gives the field and the order
comparisons needed to apply the two descent steps over general nonarchimedean
local fields.

`tameDescentIntermediateField` is the fixed field of the zero lower
ramification group for the spectral valuation. It is defined by `Langlands.Ramification.Wintenberger.inertiaField`.
This subgroup is normal, so
the fixed field is Galois over the base. The inertia fixed-field results in
`FontaineWintenberger.Ramification.Fields.Inertia` give the DVR indices
\(e(U/F)=1\) and \(e(L/U)=[L:U]\).

`isRamificationIndex_integerRing` converts the DVR index to the scaling
factor on the real-valued normalized unit orders used in building
coordinates. It applies the normalized valuation formula in
`Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.SeparableNormValuation`,
negates both sides for the order convention of `fieldOrderUnits`, and
casts to the reals.

The spectral and given valuation subrings agree by the comparison of their
valuative relations. For the intermediate field this uses the restriction of
the given relation on \(L\). The resulting ring equivalences commute with the
inclusions of the integer rings. Evaluating the DVR order on a base
uniformizer shows that the ramification index respects each of these
commutative squares. The two inertia indices therefore give
`tameDescentIntermediateField_index` and `tameDescentIntermediateField_topIndex`
in the normalized unit-order convention.

`tameDescentIntermediateField_degree` composes the order comparisons through
\(U\) and evaluates the resulting factors on a unit of order one. It
identifies any supplied normalized index of \(L/F\) with \([L:U]\).
`tameDescentIntermediateField_residueChar` identifies the residue
characteristics through the residue field inclusion. Together these
identities transfer the original tame divisibility hypothesis to the upper
step.
