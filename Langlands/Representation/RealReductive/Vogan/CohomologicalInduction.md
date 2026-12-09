# Right cohomological parabolic induction

The source is David A. Vogan, Jr., *Representations of Real Reductive Lie Groups*
(1981), `vogan-1981-representations-real-reductive`, SHA-256
`32dd344b307e26f05e45707df8470a223e9791da4ce1c76f0c26f829c447f55f`.

`ModuleRep` bundles the two Library actions satisfying `HarishChandraPair.IsGKModule`.
`ModuleRep.Intertwines` and `ModuleRep.IsEquivalent` require equivariance for both
of them. `ModuleRep.IsRightAdjointValue` describes the right adjoint to restriction
by its counit and unique factorization. It requires the pair map to have a
continuous group homomorphism and to carry a tangent curve with its tangent
vector to a tangent curve with the image tangent vector. Along with the adjoint
compatibility of the pair map, these conditions preserve the differential and
other module conditions on restriction.

For `B = L ∩ K`, the inclusion `(𝔮,B) → (𝔤,B)` uses the Lie algebra inclusion
and identity on `B`. Its right adjoint is Vogan's `pro`, the `B`-finite part of
`Hom_{U(𝔮)}(U(𝔤),−)` by Lemma 6.1.22 (printed pp. 312–313). The inclusion
`(𝔤,B) → (𝔤,K)` uses `B ↪ K` and identity on `𝔤`. Its right adjoint is the
Zuckerman functor by Lemma 6.2.10 (p. 328). The pair maps use the tangent
relations of these inclusions, and the adjunctions use the whole compact groups,
including their component groups.

`IsDerivedRightAdjointValue` implements the resolution description in Definition
6.2.11 (printed p. 329). The input has an augmented exact complex with injective
terms in the source pair category. The right adjoint is applied termwise, with
the differentials fixed by the counit equations. The output is the quotient of
cycles by boundaries, specified by a surjective linear map with the required
kernel and the two quotient actions. The representing conditions use one fixed
universe of coefficient spaces for the resolution and the adjunctions.

`IsDeterminantTwist` describes the action on the tensor product of the inflated
module with the top exterior power of the nilradical. The projection from the
parabolic algebra to the Levi algebra has kernel the nilradical and gives
inflation. In a trivialization of
the exterior line the compact-group factor is the determinant of its adjoint
action on the nilradical, and the infinitesimal factor is the trace of the
bracket action. `IsCohomologicallyInducedFromTwist` first takes `pro` of the
twisted input and then derives the Zuckerman functor as in Definition 6.3.1,
printed pp. 344–345.
