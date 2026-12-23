# A common finite Galois splitting field of two tori

`Langlands.Endoscopy.Cover.CommonSplittingFieldProof` proves
`Langlands.Endoscopy.Cover.CommonSplittingFieldStatement` (module
`Langlands.Endoscopy.Cover.FiniteDescent`) as the theorem
`Langlands.Endoscopy.Cover.commonSplittingField`. The statement: for a separable closure `K`
of a field `F` (`IsSepClosure F K`) and two commutative group schemes `T`, `T'` over `F` that
are tori (`IsTorus`),

1. there is an intermediate field `E` of `K/F`, finite-dimensional and Galois over `F`, over
   which both `T` and `T'` are split tori (`IsSplitTorus` of the base change along
   `algebraBaseMap F E`);
2. if `E ≤ E'` are intermediate fields of `K/F` and `T` is split over `E`, then `T` is split
   over `E'`.

The mathematical content is classical (Borel, *Linear algebraic groups*, 2nd ed., Ch. III,
8.12; Milne, *Algebraic Groups* (2017), 12.18–12.19): a torus splits over a finite separable,
hence over a finite Galois, extension; such an extension embeds into the separable closure,
the compositum of two finite Galois subextensions is finite Galois, and base change of a split
torus is split. The proof below uses these steps in this order; the existence of a finite
Galois splitting field is taken from the Library and is not reproved here.

## Lemmas

The helpers are in the namespace `Langlands.Endoscopy.Cover.CommonSplittingField`.

- `isSplitTorus_of_algHom`: let `L` and `E` be fields over `F` and `φ : L →ₐ[F] E`. If the
  base change of `T` to `L` is a split torus, so is its base change to `E`. Proof: the
  morphism `c = Spec φ : Spec E → Spec L` satisfies
  `c ≫ algebraBaseMap F L = algebraBaseMap F E` (both are `Spec` of the structure map
  `F → E`, because `φ` is an `F`-algebra map). The base change to `E` is therefore
  isomorphic, by `GroupScheme.baseChangeCompIso`, to the base change along `c` of the base
  change to `L`, which is split by `IsSplitTorus.baseChange`; `IsSplitTorus.of_iso`
  transports splitting along the isomorphism.
- `exists_intermediateField`: a torus `T` over `F` splits over a finite Galois intermediate
  field of the separable closure `K`. Proof: `Langlands.GroupScheme.torusFiniteGaloisSplitting`
  (the Library's proof of `TorusFiniteGaloisSplittingStatement`) gives an abstract field `L`,
  finite-dimensional and Galois over `F`, over which `T` splits. Since `L/F` is separable and
  `K` is separably closed, `IsSepClosed.lift` gives an `F`-embedding `φ : L → K`. Its image
  `φ.fieldRange` is an intermediate field isomorphic to `L` over `F`
  (`AlgEquiv.ofInjectiveField`), hence finite-dimensional
  (`LinearEquiv.finiteDimensional`) and Galois (`IsGalois.of_algEquiv`), and `T` splits over
  it by `isSplitTorus_of_algHom` applied to that isomorphism.

## The theorem

`commonSplittingField`:

- Part 2 is `isSplitTorus_of_algHom` applied to the inclusion
  `IntermediateField.inclusion : E →ₐ[F] E'` given by `E ≤ E'`.
- Part 1: `exists_intermediateField` gives finite Galois intermediate fields `E₁` splitting
  `T` and `E₂` splitting `T'`. Their compositum `E₁ ⊔ E₂` is finite-dimensional over `F`
  (Mathlib's instance `IntermediateField.finiteDimensional_sup`), normal
  (`IntermediateField.normal_sup`) and separable (`IntermediateField.isSeparable_sup`), hence
  Galois (`isGalois_iff`). Both tori split over it by `isSplitTorus_of_algHom` applied to the
  inclusions `E₁ ≤ E₁ ⊔ E₂` and `E₂ ≤ E₁ ⊔ E₂`.

No hypothesis beyond those of the statement is used; there is no assumption on the
characteristic of `F` or on the ranks of the tori. The theorem uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.
