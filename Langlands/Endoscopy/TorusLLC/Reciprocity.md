# Reciprocity conventions for the local Weil groups of the triplets

This module specifies the reciprocity data used to normalize the correspondence for tori
(`Langlands.Endoscopy.TorusLLC.Basic`), for the three Weil projections of
`Langlands.Endoscopy.MW.Triplet`. Declarations are in `Langlands.Endoscopy.TorusLLC`.
A reciprocity datum `r` has a homomorphism `r_E : W_E →* Eˣ` for every finite
subextension `E` of `F̄/F`, where `W_E = weilSubgroup q E`.

## Abelianization maps

`IsWeilReciprocity q r` says that for every finite `E`, with `E` given its module
topology over `F`, the map `r_E` is continuous, surjective, and its kernel is the closure
of the commutator subgroup of `W_E`. Thus `r_E` induces an isomorphism of groups
`W_E^{ab} ≅ Eˣ`, as in Tate, *Number theoretic background*, (1.4.1) and (1.4.3).

## Nonarchimedean fields

`nonarchProjection F` is `Weil.Local.SepClosed.localProjection F F̄`, the projection of
the actual local Weil group used by `MW.NonarchTriplet`.

For a finite subextension `E`, install the spectral local-field structure of
`Langlands.LocalField.FiniteExtension` (`valuativeRel`, `normedField`, `isLocalField`).
`IsGeometricReciprocityAt F E r_E` says: for every finite abelian extension `L/E` inside
`F̄` and every `w ∈ W_E`, the restriction to `L` of the image of `w` in `Gal(F̄/E)` is
`ClassFieldTheory.Local.Artin.geometricFiniteArtin E L (r_E w)`, the local Artin symbol of
`r_E(w)` in the geometric normalization (a uniformizer acts on unramified extensions as
the inverse of the arithmetic Frobenius). `IsGeometricReciprocity F r` asks this for every
finite `E`. Thus geometric Frobenius elements of `W_E` correspond to uniformizers of `E`:
this is the convention of Tate (1.4.1), printed p. 6 (PDF p. 15), and of the Library's
`Weil.Local.SepClosed.localDegree`, whose degree-one elements are the geometric Frobenius
lifts.

`IsArithmeticReciprocityAt` and `IsArithmeticReciprocity` are the same conditions with
`arithmeticFiniteArtin`, which is the geometric symbol of the inverse unit. Hence `r` is
arithmetic exactly when `Reciprocity.inv r` is geometric; this is the opposite
convention by inversion.

Since the norm groups `N_{L/E}(Lˣ)` of the finite abelian extensions are exactly the open
subgroups of finite index of `Eˣ` (the existence theorem), whose intersection is trivial,
at most one reciprocity datum satisfies either normalization. Existence is local class
field theory for the Weil group. `Langlands.Endoscopy.TorusLLC.NonarchReciprocityStatement`
states both, together with `IsWeilReciprocity`; this module states neither.

## Complex numbers

`complexProjection` is the trivial projection `ComplexWeil →ₜ* Gal(ℂ̄/ℂ)` of
`MW.ComplexTriplet`, where `ComplexWeil = ℂˣ`. Every finite subextension of `ℂ̄/ℂ` is
`ℂ` itself, and `W_E` is all of `ℂˣ`. `complexReciprocity` maps `z` to its image under
`algebraMap ℂ E`: the identity of `W_ℂ = ℂˣ` (Tate (1.4.3), printed p. 6, PDF p. 15).

## Real numbers

`MW.realWeilProjection` sends the real Weil group `RealWeil = ℂˣ ∪ ℂˣ j` to
`Gal(ℝ̄/ℝ)` through `Weil.Archimedean.RealWeil.toGalois` and the isomorphism
`realClosureEquiv : ℂ ≃ₐ[ℝ] ℝ̄` (`IsAlgClosure.equiv`), as recorded by
`realWeilProjection_apply`. The finite subextensions are `ℝ` and `ℝ̄ ≅ ℂ`.

- `parity_eq_false_of_mem_top`: the Weil group of `E = ⊤` consists of the elements
  `z ∈ ℂˣ`, since `j` acts as complex conjugation; `complexPart_mul_of_parity` gives
  multiplicativity of the `ℂˣ`-coordinate there.
- `realTopReciprocity E h`, for `h : E = ⊤`, sends `z ∈ ℂˣ` to `realClosureEquiv z`,
  read in `E` through `IntermediateField.equivOfEq h` and `IntermediateField.topEquiv`.
- `realBottomReciprocity E` is `Weil.Archimedean.RealWeil.abelianCoordinate`,
  `z j^b ↦ (-1)^b z z̄`, followed by `algebraMap ℝ E`.
- `realReciprocity` uses `realTopReciprocity` when `E = ⊤` and `realBottomReciprocity`
  otherwise, that is, when `E` is `ℝ`.

This is Tate's convention (1.4.3), printed p. 6 (PDF p. 15): `W_ℂ^{ab} = ℂˣ` by the
identity, and `W_ℝ^{ab} ≅ ℝˣ` by `z ↦ z z̄`, `j ↦ -1`. The opposite convention is
`Reciprocity.inv`.

## Sources

J. Tate, *Number theoretic background*, Corvallis Part II (1979), §1.4.1 and §1.4.3,
printed p. 6 (PDF p. 15), source `tate-1979-number-theoretic-background`. The geometric
and arithmetic finite Artin maps are those of `Langlands.ClassFieldTheory.Local.Artin`.
The abelianization condition, the Artin-symbol characterization and the explicit
archimedean maps are this module's formulations of Tate's reciprocity maps; the
characterization by finite Artin symbols is Tate's condition that `W_E^{ab} → Gal^{ab}`
composed with reciprocity is the reciprocity law of local class field theory.
