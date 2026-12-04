# The closed triviality locus of a semistable Picard identity class

`semistablePicardIdentityTrivialLocus` works with a semistable curve
`f : X ⟶ Spec R` over a noetherian ring `R`, a subfunctor `A` of the relative
Picard functor satisfying `IsPicardFibreIdentity`, and smooth representatives of
the Picard functors restricted to all field points of the base. For a locally
noetherian scheme `T` over `Spec R` and a line bundle on `X ×_R T` whose
relative class belongs to `A`, it gives a closed immersion `Z ⟶ T` through which
a morphism `W ⟶ T` factors exactly when the pulled-back relative class is the
unit.

The test scheme `T` is locally noetherian, which is the setting of the unit
seesaw theorem used here. For a proper flat family that theorem cuts out the
locus where a bundle is Zariski locally trivial over `T`. It requires the universal
isomorphism on regular functions, the invertible dual, and the criterion that
nonzero sections of both the bundle and the dual on a field fibre force
triviality. Geometrically reduced and connected fibres give the regular functions
condition. Componentwise degree zero in the Picard identity component gives
triviality from a nonzero section of the bundle itself.

The neutral class criterion identifies the resulting closed immersion with the
locus where the relative class is the unit. This scheme-level triviality locus,
cut out by the unit seesaw theorem, is a step of the closed-diagonal argument
implemented in the Library for the separatedness assertion of Bosch, Lütkebohmert
and Raynaud, *Néron Models* (1990), §9.4, Theorem 1 (printed p. 259, PDF p. 266).
The proof in the source proceeds differently, through §9.3, Theorem 7 and an ample
line bundle.
