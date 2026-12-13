# Pullback and abelian cohomology of integral coefficients

The monoidal unit of abelian sheaves is canonically isomorphic to the sheafification of the constant presheaf of integers. The map `abUnitToConstantInt` gives this isomorphism in the direction to the constant integer sheaf. It identifies the monoid unit of the integral coefficient sheaf with its class of \(1\) in the abelian sheaf.

The proof of `integralAbelianUnit_upperStar` computes the adjoint of the comparison at the constant integer sheaf using the restriction of \(1\). The comparison of inverse image with forgetting scalars then sends the class of \(1\) to the monoid unit in the target. Composition and naturality of the exact-functor Ext maps give `integralExtToProEtaleH_pullback`, including postcomposition with an arbitrary map of the pulled-back coefficient module.
