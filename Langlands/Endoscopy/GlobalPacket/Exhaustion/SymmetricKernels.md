# Approximation with independent local involutions

This derived analytic assertion addresses the symmetric Hecke algebra in Arthur, *The Endoscopic Classification of Representations*, §1.5, pp. 45–46, Theorem 1.5.2 and (1.5.3)–(1.5.5). It supplies a condition for applying `HeckeEquivalenceStatement` in the presence of local outer symmetries.

For an affine group scheme $G$ over a number field, smooth of relative dimension $d$ and locally of finite type, let $A=G(\mathbb A)$. The map `changePlace` replaces the $v$-component of an adelic point by its image under the prescribed local continuous group automorphism $\sigma_v$, keeping all other components. `LocalInvolutions` requires each $\sigma_v$ to be involutive, each pullback on functions to preserve the Hecke module, and the automorphisms at almost all finite places to carry the prescribed open subgroup into itself.

`SymmetricKernelsStatement` assumes `HeckeLevelsStatement` and `HeckeKernelsStatement`. Take the identity twist, trivial central subgroup and a compatible level family that contains the components of every compact set uniformly outside a finite set (`HeckeData.Covers`). Under `LocalInvolutions` the following conclusions hold.

* Every one-place change is multiplicative, involutive and preserves adelic Haar measure.
* The locally symmetric submodule consists of Hecke tests fixed by pullback at every single place.
* The family `LevelTest` of locally symmetric tests at finite levels satisfies `ApproximatesLocalKernels` for Haar measure. The prescribed finite places can always be included, and the test is close in $L^1$ to a nonnegative kernel of integral one supported in any given identity neighbourhood.

The changes at different places are imposed independently. The assertion requires compatibility of the Hecke data with these automorphisms. It makes no assertion of equivalence of individual representations under the full group action.
