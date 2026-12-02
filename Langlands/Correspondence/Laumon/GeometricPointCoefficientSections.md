# Coefficient sections at a separably closed point

`GeometricPointCoefficientSectionsStatement` compares two descriptions of
stalk dimension used in the specialization sequence of Laumon (1987),
(2.3.2), pp. 159–160. Let `t : Spec F ⟶ X` be a point with `F` separably
closed and `X` Noetherian. For any prime `ℓ`, bounded constructible
`ℚ̄_ℓ`-complex `K` on `X` and integer `n`, the coefficient sections
construction applied to `Lt^* K` yields a finite cohomology module in
degree `n` over the ring of global sections of the condensed coefficient
ring. Its rank equals the dimension of the geometric stalk of the adic
cohomology sheaf `𝓗ⁿ(K)` at `t`.

## Derived sections on the point

The regular-module description of coefficient sections gives the direct-image
comparison by adjunction. The pullback of the regular module identifies with
the regular module on the source, preserving the constant scalar action. The
right adjoint of the exact pullback preserves K-injective complexes, so the
comparison also identifies the total right derived functors. On a separably
closed point the regular module is projective, which makes coefficient
sections exact there. `pointSectionsCohomologyIso` uses these facts to
identify the module constructed via `RΓ(Spec ℤ, Rπ_* D)`, for the structure
map `π : Spec F ⟶ Spec ℤ`, with the coefficient sections of `𝓗ⁿ(D)` on
`Spec F`.

## Comparison with adic stalk dimension

`homologyLeftDerivedUpperStarAdicIso` applies exactness of pullback and the
pullback compatibility of the equivalence between adic sheaves and
condensed coefficient module objects. It identifies the cohomology sheaf
of `Lt^* K` with the module object associated to the pulled-back adic
cohomology sheaf. That sheaf is constructible on a field and hence lisse.
Over the separably closed field it is isomorphic to a finite biproduct of
the adic unit.

The equivalence takes the adic unit to the regular module. Its coefficient
sections are free of rank one because every regular-module endomorphism
over a separably closed point is multiplication by a unique constant.
Additivity therefore identifies the sections of the biproduct with a
finite product of copies of the coefficient ring. The adic unit on the
connected point has a one-dimensional space of adic global sections, so
the geometric stalk dimension is the size of the same biproduct.
`finite_finrank_pointSectionsCohomology_leftDerivedUpperStar` combines
these comparisons.
