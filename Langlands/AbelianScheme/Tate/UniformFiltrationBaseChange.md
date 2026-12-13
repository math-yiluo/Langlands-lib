# Uniform Tate filtrations under pointed base change

`monodromyEnd` writes rational prime Tate monodromy as a monoid homomorphism to endomorphisms. This allows powers of loops to be taken directly to powers of the acting endomorphisms.

Suppose a pointed morphism sends two loops upstairs to $g^r$ and $k$ downstairs for some positive $r$. If the pullback of an abelian scheme has a uniform Tate filtration for those loops at parameter $q^r$, `hasUniformTateFiltration_of_baseChange` gives one for $g,k$ at parameter $q$. The inverse of the rational Tate base change equivalence intertwines the indicated operators by naturality. The result then follows from `HasUniformTateFiltration.of_equiv_pow`.

`fundamentalGroupMap_fieldPointGaloisActionAt_inv` supplies a way of verifying the loop identities when the source is a field spectrum. If the field automorphism induces the inverse of the chosen point automorphism on spectra, its loop maps to the inverse precomposition loop. On every finite étale fibre this follows by precomposing a lift and projecting from the pullback.
