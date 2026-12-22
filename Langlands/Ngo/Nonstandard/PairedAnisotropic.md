# The common anisotropic open

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.10.2–5 and 6.1, defines anisotropy by finiteness of the group of components of the Picard stack at a geometric parameter. The paired comparison in §§4.18 and 8.8.1–2 uses a common anisotropic open. Here this identification follows from the two separate neutral component calculations of §4.10.3.

## Geometric input for one group

`HasNeutralCoinvariants Y J C` requires a smooth affine group on the curve, a `NeutralInclusion` of its relative identity component $N$ (in particular the dimension bound and connected fibres on a nonempty open), and an additive isomorphism from the components of the stack of $N$-torsors to $C$. Over an algebraically closed field on an irreducible Noetherian curve locally of finite type, the [neutral reduction theorem](../Hitchin/NeutralReductionProof.md) and its [consequence for components](../Hitchin/NeutralReduction.md) give finiteness of the components for $J$ if and only if $C$ is finite.

`HasNeutralMonodromy` requests this input for each geometric parameter, with the group obtained by specializing the centralizer and with $C$ the integral cocharacter coinvariants for each [pointed image](PairedImages.md) at the generic point of the geometric curve fibre. The monodromy uses the residue field of that generic point. This condition must be proved for the centralizers in an application. It concerns only one group at a time.

## Comparison

Use a smooth proper geometrically connected curve and `PairedCoefficients` with finite outer group, both twisted Weyl actions, the same line bundle and the two represented bases. Assume `HasNeutralMonodromy` on both generically regular bases. The geometric curve is irreducible by smoothness and connectedness. The regular locus in it is nonempty by compatibility of generic regularity with pullback. It therefore contains the generic point. At this point `pairedImagesAt` constructs actual monodromy subgroups with the same coinvariant finiteness test. The [compatibility of the universal parameters](PairedBase.md) identifies the transported parameter with the one on the second base. Applying the neutral reduction on both sides proves `components_finite_iff`.

`anisotropic_preimage_iff` shows that an open on the second regular base satisfies the geometric definition of the anisotropic open exactly when its inverse image does on the first. Given opens on both sides satisfying that definition, `anisotropic_preimage` proves equality by testing at algebraic closures of residue fields. `anisotropicIso` restricts the regular isomorphism to the two opens over the original field. Its inclusion square commutes, and `anisotropicIso_parameter` identifies the restricted universal parameters. These results do not construct the neutral component isomorphisms or prove the stable direct image comparison of §8.8.2.
