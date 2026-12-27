# Rigidification over a field from a smooth atlas

Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §4.5.6 and
Proposition 4.5.7, consider the rigidification of the Picard stack by a mark
with regular semisimple characteristic. Here the parameter is a fixed field
point. The sheaf assertion below precedes the geometric atlas hypothesis.

For an affine, flat, locally finitely presented commutative group scheme on
the coefficient space, `RigidifiedRepresentation.ofAtlas` assumes injectivity
of marked evaluation on every test over the field and a `SmoothEtaleAtlas`
for the classes. Such an atlas specifies an immersed diagonal and an étale
surjection from a smooth scheme. Fppf descent of the classes follows from
`rigidifiedClasses_isSheaf`. Restricting to the étale topology gives the
input to `ofSpace`, which uses the contracted product group law and scheme
representability of separated group algebraic spaces over a field. This gives
a smooth commutative group scheme with its multiplicative representation of
the classes and thinness on every test. `ofAtlas_separated` proves that its
structure morphism is separated.

Now take the outer and line bundle twists of the regular centralizer attached
to a Kostant pair with the specified comparison. Assume good characteristic,
a finite twisting group, compatibility of the pinning and lattice actions,
and a smooth proper geometrically connected curve of relative dimension one.
Over the parameter field choose a mark with regular semisimple characteristic.
`lineMarked_injective` then supplies the testwise injection. The twisted
centralizer is affine and smooth, so `lineRigidified_isSheaf` gives the fppf
sheaf property for the rigidified classes without any atlas assumption.
With `SmoothEtaleAtlas` as additional input, `lineRigidifiedOfAtlas` and
`lineRigidifiedOfAtlas_separated` give the representation and separatedness
above for this centralizer. The results leave the construction of the atlas
and the relative representability assertion over the entire open of marked
parameters outside their scope.
