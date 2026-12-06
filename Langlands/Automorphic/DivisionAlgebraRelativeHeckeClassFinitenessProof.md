# Finiteness of the Hecke class relative to a division-algebra summand

`Langlands.Automorphic.DivisionHeckeClass.divisionAlgebraRelativeHeckeClassFiniteness`
proves `DivisionAlgebraRelativeHeckeClassFinitenessStatement`. Under the statement's
hypotheses, only finitely many indices of the Hilbert sum family correspond to
summands with the spherical Hecke characters of `T₀` outside `Ω` and an isometric,
equivariant copy of an irreducible archimedean constituent of `T₀`.
[Statement and sources](DivisionAlgebraRelativeHeckeClassFinitenessStatement.md)

## Lean proof

`divisionOutsideComponentsPlaceLevel` gives a uniform open subgroup at each place
in `Ω` using the comparison of gamma factors and the local level estimates. This
is the local level argument of the corollary in Deligne–Kazhdan–Vignéras,
B.1.e, using conductor bounds as in B.1.d.
[Place-level proof](DivisionOutsideComponentsPlaceLevelProof.md)

The theorem passes this result to `divisionAlgebraRelativeHeckeClassPlaceLevelReduction`.
The reduction assembles a common finite adelic level using the spherical levels
outside `Ω`. Archimedean isotypy makes the archimedean constituent common to the
class. Fixed-level finiteness on the compact quotient then bounds the set of
indices with that level and constituent, which contains the indices of the
relative Hecke class.
[Place-level reduction](DivisionAlgebraRelativeHeckeClassPlaceLevelReduction.md)
