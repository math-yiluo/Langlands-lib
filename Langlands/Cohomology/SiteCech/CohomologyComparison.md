# Čech cohomology and derived Hom on term-acyclic coefficients

`Langlands.Cohomology.SiteCech.CohomologyComparison` identifies the cohomology
of the Čech cochain complex of an arrow of presheaves with the right derived
functors of linear Hom out of the free sheaf on its target, for coefficient
sheaves that are acyclic for every Čech term functor.

## Setting

`J` is a Grothendieck topology on a category `C`, `R` a commutative ring with
sheafification of `R`-module presheaves available, and
`f : Arrow (Cᵒᵖ ⥤ Type w)` an arrow of presheaves of sets. The Library module
`Langlands.Cohomology.SiteCech.FreeNerve` supplies the free chain complex
`freeCechChainComplex J R f` of the Čech nerve of `f`, its augmentation
`freeCechAugmentation J R f` to the free sheaf on `f.right`, the cochain complex
functor `cochainComplexFunctor J R f` (linear Hom from the free chain complex into
a coefficient sheaf) and its cohomology `cohomologyFunctor J R f n`.

## Main declarations

- The instance `(cochainComplexFunctor J R f).Additive`, and the instance that
  every term functor `ComplexDerivedComparison.term (cochainComplexFunctor J R f) j`
  preserves finite limits: each term is linear Hom out of a fixed free sheaf.
- `targetHom J R f`: linear Hom out of the free sheaf on `f.right`.
- `cohomologyZeroIsoTargetHom J R f`, assuming the augmentation is a
  quasi-isomorphism (`QuasiIso (freeCechAugmentation J R f)`): a natural
  isomorphism `cohomologyFunctor J R f 0 ≅ targetHom J R f`.
- `cohomologyIsoDerivedTargetHom J R f n`, assuming in addition that the
  category of sheaves has enough injectives and that both categories have
  chosen derived categories: a natural isomorphism, on the full subcategory of
  coefficient sheaves satisfying
  `ComplexDerivedComparison.TermAcyclic (cochainComplexFunctor J R f)`, from
  `cohomologyFunctor J R f n` to `(targetHom J R f).rightDerived n`.

## Proof

Since the augmentation is a quasi-isomorphism, the free sheaf on `f.right` is
the cokernel of the first differential of the free chain complex: the degree
zero homology of a complex in nonnegative degrees is its cokernel there. Maps
from this cokernel into a sheaf `F` are therefore exactly the degree-zero
cochains killed by the differential. Precomposition with the augmentation thus
gives an isomorphism onto the degree-zero cycles, which are the degree-zero
cohomology; this isomorphism is natural in `F`.

Vanishing of positive Čech cohomology on injective coefficient sheaves is the
Library theorem `isZero_cohomologyFunctor_obj_of_injective`
(`Langlands.Cohomology.SiteCech.InjectiveCoefficients`). Together with the
degree-zero isomorphism and left exactness of `targetHom J R f` (linear Hom
preserves limits), the dimension-shifting comparison
`ComplexDerivedComparison.comparisonNatIso`
(`Langlands.Cohomology.ComplexDerivedComparison`) gives
`cohomologyIsoDerivedTargetHom`.
