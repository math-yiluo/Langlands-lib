# The functorial cone of specialization on a distinguished triangle

Module `Langlands.Correspondence.Laumon.ChartSpecializationConeDistinguished`, namespace
`Langlands.Henniart.Laumon`. Everything in the module is proved.

## Results

Let `f : X ⟶ Spec A` be a chart with `ι : A →+* endStrictRing k`, and let `Λ` be a commutative
ring object of condensed abelian groups. Complexes are objects of the derived category of
`condensedRingObj Λ`-modules on the pro-étale site of the strict chart
`(traitNearbyModel ι f).total`, which is `strictChart ι f`.

- `exists_distinguished_chartConeTriangle Λ f hg`: if `g₁ : K₁ ⟶ K₂` and `g₂ : K₂ ⟶ K₃` are the
  first two morphisms of a distinguished triangle, then so are the third components
  `((chartConeTriangle Λ f).map g₁).hom₃` and `((chartConeTriangle Λ f).map g₂).hom₃`.
- `exists_distinguished_chartSpecializationCone Λ f h hg`: under the same hypothesis, the images
  of `g₁` and `g₂` under the functor of the functorial cone of specialization
  `chartSpecializationCone Λ f h` are the first two morphisms of a distinguished triangle. Here
  `h` is `StrictTraitGenericPointsWeaklyEtaleStatement`, the hypothesis under which
  `chartSpecializationCone` is defined.

## Proof

`chartConeTriangle Λ f` is `derivedConeTriangle` of the whiskered unit `i^* ⟶ i^* j_* j^*` of the
adjunction `j^* ⊣ j_*` (module `Langlands.Correspondence.Laumon.ChartSpecializationCone`). Here
`i` is the inclusion of the special fibre and `j` the projection from the geometric generic
fibre. The first statement is `exists_distinguished_derivedConeTriangle` (module
`Langlands.CategoryTheory.DerivedConeDistinguished`) for this natural transformation. The
transformation is passed explicitly, because it cannot be recovered by unification from the third
components. The functor of `chartSpecializationCone Λ f h` is `chartConeTriangle Λ f` followed by
the third vertex (`FunctorialCone.ofTriangleFunctor`), so the second statement is the first.

## Provenance

In SGA 7 XIII, (1.4.2), printed pp. 97–98, Deligne forms vanishing cycles as a cone of
specialization chosen functorially on complexes, which `chartSpecializationCone` does on strict
charts. Long exact cohomology sequences of vanishing cycles, as in Laumon (1987), (2.5.1), printed
p. 165, require that a distinguished triangle of complexes give a distinguished triangle of
vanishing cycles. The two statements give this for `chartSpecializationCone`, in the weak form
that suffices for long exact cohomology sequences.
