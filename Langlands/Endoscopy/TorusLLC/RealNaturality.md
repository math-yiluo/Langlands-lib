# Naturality for real tori

For a morphism \(f:T\to U\) of real tori the map of geometric cocharacter
lattices commutes with conjugation. `realFixedMap` restricts this map to
the fixed lattices. Consequently the sign attached to a fixed cocharacter
maps to the sign attached to its image. `realPointSign_map` checks this
after extension of scalars, using `realExtend_map` and the compatibility
of cocharacter evaluation with composition.

On complex points, `realGeometricEquiv_map` expresses compatibility of
`Lie.affineBaseChangeEquiv` with \(f\). Applying `GaloisPoint.norm_naturality`
through this comparison yields `realPointNorm_map`. The character of
complex points constructed from restriction of a real cocycle also
respects \(f\). Indeed `realNormCharacter_natural` applies
`trivialCorrespondence_natural` to the two restricted cocycles.

Now let \(z\) be a parameter for \(U\) and \(z'\) its pullback to the dual
of \(T\). On signs the two character evaluations agree by the pullback
formula at \(j\). On norms they agree by the result on restricted
cocycles. These tests suffice by `real_character_ext`. This proves
`realCorrespondence_natural` for arbitrary morphisms of real tori.
Together with `realCorrespondence_ordinary`, it gives
`real_isNaturalCorrespondence`.
