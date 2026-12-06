# Kollár's Theorems 36 and 27: functorial and strong resolution

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.Theorem36`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over fields k of characteristic zero, `AlgebraicGeometry.exists_functorial_resolution` gives blow-up sequences for reduced algebraic k-schemes whose smooth locus is smooth of a single relative dimension. The composite is projective and birational, the last scheme is smooth, and the composite is an isomorphism over the smooth locus. The inverse image of the singular locus is the support of a simple normal crossings divisor.

For a smooth k-morphism h : Y → X between members of this class, the sequence on Y is the pullback of the sequence on X with empty blow-ups deleted; for a smooth surjection it is the exact pullback (`Hironaka.Resolution.BR_pullback_smooth_of_class`, and `Hironaka.Resolution.BRAffine_pullback_smooth_of_class` for the affine construction on affine members). Here h has relative dimension dY − dX, where dX and dY are the relative dimensions of the smooth loci. Field-change compatibility compares an input with a specified base-change object in the class. The proof combines the existing smoothness and boundary results for the last stage with density of the smooth locus and the two comparison results for the sequence.

`AlgebraicGeometry.exists_strong_resolution` applies the functorial theorem to integral algebraic k-schemes, with no quasi-projectivity hypothesis. Irreducible components of a general input need not be disjoint, and smoothness of each individual center on the scheme being resolved is not part of the strong-resolution statement.

## Watch for

The inputs are only the reduced schemes whose smooth locus has one relative dimension; non-reduced schemes and schemes with components of different dimensions are excluded, and (4) is asserted only between inputs. Applying (4) to a given base change requires showing that it is an input; the stability of the class under change of fields and étale morphisms is not proved.

## References

[Kol07, Theorems 27 and 36].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/Theorem36.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
