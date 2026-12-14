# Local matching for a regular virtual reference

`VirtualReference.HasAtPChange` means that a rational virtual change induces a form matching the given twisted class at the distinguished prime. There is no condition on the signs or the other finite places in this definition.

`VirtualReference.exists_atP_change` treats a supplied reference in the division algebra case with regular rational entry, matching norm and the prescribed valuation of the local multiplier. It assumes a spanning injective Frobenius comparison and alternation for the reference polarization under the intrinsic Weil tower comparison.

The reference multiplier identifies the pullback factor for the polarization. The Weil tower isomorphism, the center and generator equations and the two adjoint identities give the hypotheses of `VirtualWitt.hasLocalComparison`. Every element of the represented field commutes with the action and the virtual Frobenius by the commutant condition. Applying `VirtualWitt.exists_virtual_frame` therefore gives the required rational change.
