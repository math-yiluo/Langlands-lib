# Cuspidal local targets and orbital detection

`KPTraceCoverData.HasCuspidalTarget` requires an ordinary component in the chosen completion coordinates and a character lift on the twisted finite-place extension with the restriction of the specified adelic central character. The ordinary component must be supercuspidal and the lift must be quasicuspidal. The splitting data on the extension are existential.

`HasCuspidalTarget.orbitalCuspWitness` converts these representation hypotheses into the test-function condition `HasOrbitalCuspWitness` for any distinct auxiliary place. It assumes the completion identification preserves the ground field and has continuous inverse, the realization has the specified ordinary central character and trivial split-centre action, and the two adelic characters are compatible.

The argument combines `IsKPCharacterLiftWithCentre.exists_selectingWindowPair` with the change of coordinates used for finite-place orbital matching. The ordinary scalar character is identified twice, by `scalar_eq_place` on the component and `linearRestriction_scalar` on the trace side. Compatibility on scalar powers forces triviality on the roots of unity. The two unitary characters therefore give the required local pair, with nonzero ordinary trace before averaging. The covered test is pulled back by the twisted equivalence and multiplied by the central Haar measure conversion factor from `exists_kpTrace_cover_rescaling`. This identifies the averaged functions, while the formula on the kernel gives the inverse coefficient law. Constant multiplication preserves vanishing of the lifted unipotent integrals. The auxiliary support requirement is vacuous here because the auxiliary place is distinct.

This is a local implication. It assumes the existence of the two representations with the stated cuspidality properties.

`detectingLocalPairWith_of_cuspidal` takes the ordinary model and the covered
lift as given. It allows a condition on the averaged covered function that
follows from being an inverse matrix coefficient of the transported lift.
Indeed, the change of central Haar measure cancels the rescaling of the
covered test. The average in the adelic coordinates is the pullback of the
local average. By `IsKPInverseCoefficient.comp` the same vector and linear
form exhibit the required coefficient, since the coordinate equivalence
preserves inverses. With the trivial condition and existentially chosen
models this proves `HasCuspidalTarget.orbitalCuspWitness`.
