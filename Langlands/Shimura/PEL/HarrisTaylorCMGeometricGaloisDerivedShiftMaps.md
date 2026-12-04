# Normalized shifts of the derived Galois action

This module constructs the derived parts of the Galois-equivariant
normalized finite shifts. The arithmetic, geometric and coefficient
hypotheses and the notation are those of
[Galois-equivariant normalized finite shifts](HarrisTaylorCMGeometricGaloisShifts.md),
which imports this module through the derived scalar composites.

For a shift `k`, `cmGeometricExponentShift k` is addition by `k` on the
opposite of the natural numbers. The derived shifted system
`cmHarrisGeometricGaloisDerivedShiftedAction k` is its composite with the
original derived action system. On the product of the exponent category
and the one-object Galois category, reindexing shifts the exponent and
fixes the Galois coordinate.

The normalized coefficient inclusion forms a morphism to the reindexed
diagram. To prove commutativity for a product arrow, the proof first uses
naturality of the coefficient inclusion for the exponent arrow. It then
uses `cmHarrisGeometricCoefficientGaloisIso_shiftInclusion` for the
Galois coordinate. The latter is naturality of the geometric
inverse-image comparison at the original coefficient inclusion.

The functor `CoefficientDiagram.derivedActionFunctor` sends this
morphism to `cmHarrisGeometricGaloisDerivedShiftInclusion`. The value is
definitionally equal to the componentwise natural transformation with
underlying component `RD.map (I_k.app r)`, where `RD` is derived global
sections and `I_k` is the geometric coefficient inclusion. The
`ShiftInclusion_app_hom` formula is reflexive.

The reduction uses `cmGeometricExponentReduction`, whose component at
`r` is the image of the arrow from exponent `r.unop + k` to exponent
`r.unop`. Uniqueness of parallel exponent arrows gives naturality.
Specializing the derived-action map formula at that arrow identifies
the underlying component with the image of the geometric coefficient
reduction under `RD`.

The coefficient morphism and its derived action use the original
geometric coefficient system, base-changed schemes and arithmetic
hypotheses. The shift, reduction and coefficient identities come from
the [geometric finite shifts](HarrisTaylorCMGeometricCohomology.md) and
[Galois cohomology](HarrisTaylorCMGeometricGaloisCohomology.md).
