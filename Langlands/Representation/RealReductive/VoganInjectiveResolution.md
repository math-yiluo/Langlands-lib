# Injective resolutions for Harish-Chandra pairs

`ModuleRep.cofree` uses the word coefficient construction with every linear map to the given vector space allowed. It is right adjoint to forgetting the actions, with evaluation at the empty word as counit. Throughout, the module universe contains the group and Lie algebra of the pair.

`cofree.injective` proves that this pair module is injective. Given a map into it and an injective intertwiner along which to extend, compose with the counit. Extend the resulting linear map using a linear left inverse for the injection. The cofree lift of the extension agrees with the original map on the smaller module by uniqueness of lifting.

`ModuleRep.injectiveResolution` constructs the complex used for computing derived right adjoints. Start with the cofree lift of the identity, which is injective because the counit splits it. Given a map to an injective term, lift the linear quotient by its image to obtain the next map into a cofree module. The composite is zero by uniqueness of the lift of zero. Every vector in the kernel maps to zero in the quotient by evaluation, so lies in the preceding image. Iterating this step yields `ModuleRep.isInjectiveResolution`.
