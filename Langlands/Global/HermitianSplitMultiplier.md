# Transferring congruence multipliers

`frameMultiplierLevel τ Γ N` is the image of the principal congruence
subgroup for the order Γ under the finite adelic multiplier. The definition
uses `congruencePoints`, so the congruence condition applies to both a unit
and its inverse.

`frameMultiplierLevel_subset` gives a sufficient condition for transferring
this image between two involutions on the same nonzero finite dimensional
rational algebra. Let Γ and Γ′ be stable orders for the two involutions, and
let Λ be a stable order for a possibly different involution containing Γ.
Assume every element z of the completion of Γ has z + τ(z) in twice the
completion of Λ. Away from a finite set S, assume an adelic algebra
automorphism intertwines the involutions and carries the completed source
order into the target order, after projection. The inclusion holds for
nonzero levels divisible by twice `framePlaceModulus S`.

Indeed, for x = 1 + Nz the displacement of its multiplier from one in the
algebra equals N(z + τ(z) + Nzτ(z)).
Evenness of N and stability of Γ put this displacement in 2N times the
completed Λ. `scalar_mem_adelicFrameOrder_iff` recovers the scalar congruence.
Apply `exists_frameScalarRoot` on S and `IsFrameConjugacyOn.patch_similitude`
to keep the multiplier unchanged. The formula `framePatch_sub_one` and
integrality of the projector give the congruences for the new unit and its
inverse separately.
