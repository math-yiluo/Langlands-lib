# Punctual subsheaves of the extensions of a lisse Weil sheaf

The module `Langlands.Correspondence.Laumon.LissePunctualSubsheaf`, namespace
`Langlands.Henniart.Laumon`, proves that the direct image `j_* M` and the extension by zero
`j_! M` of a lisse Weil sheaf `M` along a quasi-compact open immersion `j : U → X` over `k₀`
have no nonzero subsheaf of finite support, when `X` is irreducible and locally of finite type
over a finite field `k₀` and its generic point is not a point with finite residue field. On a
smooth curve over a finite field this is the condition on `𝓗⁻¹` in the definition of a perverse
complex (weil-conjectures' `WeilComplex.IsCurvePerverseLower`).

It imports `Langlands.MathlibBase` and, from weil-conjectures,
`WeilConjectures.WeilSheaf.SupportUpperStar`, `WeilConjectures.WeilSheaf.OpenImmersion`,
`WeilConjectures.WeilSheaf.UpperStarLowerStarAdjunction` and
`WeilConjectures.SixFunctors.ProEtale.Adic.LisseDenseOpen`.

## Setting

`k₀` is a finite field, `l ≠ char k₀` a prime, `U` and `X` are schemes over `Spec k₀` with `X`
locally of finite type over `k₀`, and `j : U → X` is a quasi-compact open immersion over
`Spec k₀`. In every theorem `X` is irreducible (`IrreducibleSpace X`) and
`hX : genericPoint X ∉ X.finitePoints`: the generic point of `X` is not a point with finite
residue field. For `X` locally of finite type over `k₀` the points with finite residue field
are the closed points, so `hX` says that `X` is not a single closed point; it holds for an
integral curve, whose generic point has transcendence degree `1` over `k₀`. `M` is a Weil sheaf
on `U` with `M.IsLisse`, and the support `G.support` of a Weil sheaf `G` on `X` is a set of
points of `X.finitePoints` (weil-conjectures' `WeilSheaf.support`).

## Contents

- `eq_zero_of_support_finite_lowerStar_of_isLisse`: every morphism `G ⟶ j_* M` from a Weil
  sheaf `G` of finite support on `X` vanishes (`j_*` is `WeilSheaf.lowerStar j`).
- `eq_zero_of_support_finite_extensionByZero_of_isLisse`: every morphism `G ⟶ j_! M` from a
  Weil sheaf `G` of finite support on `X` vanishes (`j_!` is `WeilSheaf.extensionByZero j`).
- `isZero_of_mono_extensionByZero_of_isLisse`: a Weil sheaf `G` of finite support with a
  monomorphism `G ⟶ j_! M` is zero.

## Proofs

**`eq_zero_of_support_finite_lowerStar_of_isLisse`.** The support `S` of `G` is a finite set of
closed points, so its complement `V₀` is open and `G|_{V₀} = 0`
(`WeilSheaf.isZero_upperStar_of_forall_notMem_support`). The generic point `η` of `X` lies in
`V₀`, by `hX`. Write `Ū`, `V̄₀` for the geometric fibres of `U` and `V₀` over the algebraic
closure of `k₀`, with open immersions `j̄ : Ū → X̄` and `ḡ : V̄₀ → X̄`. Every point `y` of
`Ū` specializes from a point of `Ū ×_{X̄} V̄₀`: the projection `X̄ → X` is flat (a base change
of `Spec k̄₀ → Spec k₀`), hence lifts generizations, so the specialization from `η` to the image
of `y` in `X` lifts to a generization `y'` of `j̄(y)` over `η`; `y'` lies in the open image of
`j̄`, and over `V₀` it lies in the image of `ḡ`. The morphism `G ⟶ j_* M` corresponds under the
adjunction `j̄^* ⊣ j̄_*` (`ProEtale.adicUpperStarLowerStarAdjunction`) to `φ : j̄^* G ⟶ M`, and
the source of the pullback of `φ` to `Ū ×_{X̄} V̄₀` is isomorphic to the pullback of
`ḡ^* G = 0` (`ProEtale.adicUpperStarCompIso`), so that pullback vanishes. A morphism into
the lisse `M` whose pullback to a generizing open vanishes is zero
(`ProEtale.IsAdicLisseSheaf.eq_zero_of_adicUpperStar_map_eq_zero`), so `φ = 0` and the original
morphism vanishes.

**`eq_zero_of_support_finite_extensionByZero_of_isLisse`.** The natural morphism
`j_! M ⟶ j_* M` (`WeilSheaf.extensionByZeroToDirectImage`) is a monomorphism and the composite
of `G ⟶ j_! M` with it vanishes by the first theorem.

**`isZero_of_mono_extensionByZero_of_isLisse`.** A monomorphism that is zero has zero source
(`IsZero.of_mono_eq_zero`).

## Provenance

The proof of `eq_zero_of_support_finite_lowerStar_of_isLisse` is adapted from the proof of
`AlgebraicGeometry.WeilSheaf.LisseOnDenseOpen.eq_zero_of_support_finite` in weil-conjectures,
file `WeilConjectures/DeligneLaumon/AffineLine/Punctual.lean`, commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`, SHA-256
`f544ce341aeb047529d679673651331a03441fae50cd83f3a9dfd86aa0682dee`, Copyright (c) 2026 Claude,
Apache License 2.0 (`licenses/WeilConjectures/LICENSE`). That theorem treats a lisse sheaf on a
dense open of the affine line, and finds the generizing point from the generic point of the
irreducible geometric line. Here the affine line is replaced by an irreducible `X` locally of
finite type over `k₀` satisfying `hX`, and the generizing point is found by flatness of the
projection of the geometric fibre instead. The Lean file states the adaptation and the change in
its header. The two theorems on `j_! M` are not in that file.

For a perverse complex `K` on a smooth curve, `𝓗⁻¹(K)` has no nonzero subsheaf of finite
support: this is the condition on `𝓗⁻¹` in the description of perverse sheaves on a curve
([BBD] A. A. Beilinson, J. Bernstein, P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982),
(4.0)). The proof of Lemme (2.2.1.1), p. 155, in G. Laumon, *Transformation de Fourier,
constantes d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987),
131–210, literature id `laumon-1987-fourier-weil`, invokes that general condition for a perverse
`K`. The theorems of this module establish it for `K = j_!M[1]`, whose `𝓗⁻¹` is `j_! M`.
