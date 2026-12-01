# The end field at `0` and the function field of the affine line

Module `Langlands.Correspondence.Laumon.OriginEndFieldComparison`, namespace
`Langlands.Henniart.Laumon`.

Let `k` be a field, `A = affineLine k` and `K(A) = (affineLine k).functionField`. The end field
`endField k` (module `Traits`) is the separable closure of `k(x)` in `k((x))`; the coordinate of
the end at `0` is the uniformizer `t = x`. This module constructs the embedding
`K(A) → endField k` through the local ring of `A` at the origin and shows that, followed by the
generic point of `𝔾_m`, its spectrum is the punctured end trait at `0`. Laumon ((2.1.1),
p. 151) works with a henselian discrete valuation ring `R` with
`k{x} ⊂ R ⊂ k[[x]]`, where `k{x}` is the henselization of the local ring `k[x]_{(x)}`; here
`endField k` plays the role of the fraction field of `R`, and `originFunctionFieldHom` that of
the inclusion of `K(A) = k(x)` into it.

## Statements

Global sections (`k` any field):

- `lineSectionsEquiv : Γ(A, ⊤) ≃+* k[X]`: global sections of the affine line, through
  `affineLine.isoSpecPolynomial`.
- `originEndEval : k[X] →+* endField k`: evaluation of a polynomial at `t`.
  `originEndEval_eq`: it is the inclusion `k[X] → k(x) → endField k`; `originEndEval_injective`.
- `originEndSections : Γ(A, ⊤) →+* endField k`, the composite of the two maps above;
  `originEndSections_injective`.
- `specMap_originEndSections`: `Spec (originEndSections k)` equals
  `puncturedEndToLine k .zero ≫ (affineLine k).toSpecΓ`.

The local ring at the origin:

- `originPoint k`: the image `endTraitToChart k .zero (closedPoint (endRing k))` of the closed
  point of the end trait at `0`.
- `originStalkHom`: the ring map from the stalk of `A` at `originPoint k` to `endField k`, the
  map `Scheme.stalkClosedPointTo (endTraitToChart k .zero)` to the end ring followed by the
  inclusion of the end ring.
- `specMap_originStalkHom`: `Spec (originStalkHom k)` followed by
  `(affineLine k).fromSpecStalk (originPoint k)` is `puncturedEndToLine k .zero`.
- `originStalkHom_germ`: on the germ of a global section `a`,
  `originStalkHom k (germ a) = originEndSections k a`.
- `originStalkHom_injective`: `originStalkHom k` is injective.

The function field:

- `originFunctionFieldHom : K(A) →+* endField k`: the extension `IsFractionRing.lift` of
  `originStalkHom k` to the fraction field of the stalk.
- `originFunctionFieldHom_algebraMap`, `originFunctionFieldHom_comp_algebraMap`: it extends
  `originStalkHom k`.
- `specMap_originFunctionFieldHom_comp_curveGenericPoint`:
  `Spec (originFunctionFieldHom k) ≫ curveGenericPoint A (gmOpen k) = puncturedEndToGm k .zero`.
- `fourierPoint_zero`: `fourierPoint k 0 = originPoint k`; the rational point `0` of `A` is the
  origin.
- `exists_originFunctionFieldHom_eq`: every element of `k(x)`, viewed in `endField k`, is the
  image of an element of `K(A)`.

## Proofs

- `specMap_originEndSections` unfolds `puncturedEndToLine` and uses the naturality of
  `toSpecΓ`: both sides are the spectrum of the same ring map.
- `specMap_originStalkHom` combines `Scheme.Spec_stalkClosedPointTo_fromSpecStalk` with
  `puncturedEndToTrait_comp_endTraitToChart_zero` (module `EndProjectiveStalk`).
- `originStalkHom_germ` compares spectra: by `specMap_originEndSections`,
  `specMap_originStalkHom` and `Scheme.fromSpecStalk_toSpecΓ` the two ring maps
  `Γ(A, ⊤) → endField k` have the same spectrum, and `Spec.map` is injective.
- `originStalkHom_injective`: the stalk is a localization of `Γ(A, ⊤)` at a prime
  (`IsAffineOpen.isLocalization_stalk`). An element `f` with image `0` satisfies `f s = germ a`
  with `s` invertible (`IsLocalization.surj`). Then `originEndSections k a = 0`, so `a = 0` by
  `originEndSections_injective`, and `f = 0`.
- `specMap_originFunctionFieldHom_comp_curveGenericPoint` is checked after composition with the
  open immersion `gmOpen k → A`. There `curveGenericPoint` is the map from the spectrum of the
  function field through the stalk at the origin (`specMap_comp_fromSpecStalk_genericPoint`),
  and the claim reduces to `specMap_originStalkHom` and the definition of `puncturedEndToGm` as a
  lift through `gmOpen k`.
- `fourierPoint_zero` applies `eq_endTraitToChart_zero_of_not_mem_basicOpen` (module
  `EndProjectiveStalk`): the coordinate vanishes at the rational point `0`, so this point lies
  outside the basic open of the coordinate.
- `exists_originFunctionFieldHom_eq` writes `f = p / q` with `p, q ∈ k[X]` and takes the
  quotient of the images in `K(A)` of the germs of `p` and `q` at the origin; on germs,
  `originFunctionFieldHom k` is evaluation at `t` (`originStalkHom_germ`, `originEndEval_eq`).

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), (2.1.1), p. 151: the henselian trait of `A` at a point and
  its generic point.

## Axioms

`#print axioms` reports `propext`, `Classical.choice` and `Quot.sound` for
`specMap_originFunctionFieldHom_comp_curveGenericPoint`, `fourierPoint_zero` and
`exists_originFunctionFieldHom_eq`.
