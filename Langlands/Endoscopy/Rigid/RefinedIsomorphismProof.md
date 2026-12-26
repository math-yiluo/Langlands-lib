# Isomorphisms of refined endoscopic data

The module `Langlands.Endoscopy.Rigid.RefinedIsomorphismProof` proves
`RefinedIsomorphismStatement` of `Langlands.Endoscopy.Rigid.RefinedDatumStatement` as the theorem
`Langlands.Endoscopy.Rigid.refinedIsomorphism`: if `(H, 𝓗, ṡ, η)` and `(H', 𝓗', ṡ', η')` are
refined endoscopic data refining `D` and `D'` (`IsRefinedEndoscopicDatum`) and `g` is an
isomorphism of refined endoscopic data between them (`IsRefinedIsomorphism`), then `g` is an
isomorphism of the underlying ordinary endoscopic data (`IsEndoscopicIsomorphism`).

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
559–632 (`kaletha-rigid-inner-forms-2016`, SHA-256
`fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`), §5.3, printed p. 599
(PDF p. 42), where the assertion is stated as clear ("Clearly, an isomorphism of refined
endoscopic data induces an isomorphism between the corresponding ordinary endoscopic data").
The proof below supplies the argument for the Library's formulation.

## Notation

`p : X_*(T̄_H) → π₁(H)` and `p' : X_*(T̄_{H'}) → π₁(H')` are the pinned projections of the two
data (`IsPinnedProjection`), with `jH(χ ∘ p) = s` and `jH'(χ' ∘ p') = s'` for
`χ = centerImage ṡ`, `χ' = centerImage ṡ'` (the field `image` of `IsRefinedEndoscopicDatum`).
The isomorphism `g` comes with `β : H → H'`, `β̄ : H̄ → H̄'` with `q ≫ β̄ = β ≫ q'`, and the
data of `IsDualToConjugation`: `h ∈ H'(K)`, `e : T̄_{H,K} → T̄_{H',K}` with
`(β ∘ ι_H)_K` followed by `Int(h)` equal to `ι_{H',K} ∘ e`, and `x ∈ Ĥ'` with
`x g jH(t ∘ e_*) g⁻¹ x⁻¹ = jH'(t)` for all `t` in the dual torus of `H'`. For a morphism `f` of
connected reductive groups, `f_*` is `fundamentalGroupMap f`.

## Naturality of pinned projections

`transportedPinnedChoice d β hH'` is the presentation (`Choice`) of `π₁(H')` whose torus is the
torus `T̄` of the splitting `d` of `H`, embedded through `ι ≫ β`. It is a maximal torus by
`galoisPinning_isMaximalTorus` and `IsMaximalTorus.comp_iso`; the derived subgroup and its simply
connected cover are those of `chosenChoice`.

`IsPinnedProjection.map_iso` proves `β_*(p ν) = p'(ν ≫ e)`. By `IsPinnedProjection.eq_comparison`
(module `Langlands.Endoscopy.Rigid.RefinedCocycleProof`), `p` and `p'` are the canonical comparisons
from the presentations `pinnedChoice d` and `pinnedChoice d'` to the chosen presentations,
composed with the quotient maps. The proof then uses `algebraicFundamentalGroupMap` and
`algebraicFundamentalGroupComparison`:

1. Naturality of induced maps under changes of presentation, with the identity comparison of the
   chosen presentation of `π₁(H')`, rewrites `β_*` applied to the comparison from `pinnedChoice d`
   as the induced map `pinnedChoice d → chosenChoice H'` of `β`.
2. The geometric restriction of `β` to `T̄_H` factors through the transported presentation with
   the identity of `T̄_{H,K}` (this is `Functor.map_comp`). The induced-map law then evaluates the
   map at `p_{T̄}(ν)` as the comparison from the transported presentation applied to its class of
   `ν`.
3. The transported presentation is compared with `pinnedChoice d'` by the geometric conjugation
   `Int(h)` with torus isomorphism `e`, which is the torus condition of `IsDualToConjugation`. The
   coherence of comparisons and the conjugation law of the comparison give the class of `ν ≫ e`
   in the presentation `pinnedChoice d'`, followed by its comparison to the chosen one, that is,
   `p'(ν ≫ e)`.

## The main argument

Let `β⁻¹_*` be the map `π₁(H') → π₁(H)` induced by `β⁻¹`. Functoriality
(`algebraicFundamentalGroupFunctor`) gives `β⁻¹_* ∘ β_* = id`, since `β ≫ β⁻¹ = 𝟙` and the
identity induces the identity comparison. It also gives `q_* ∘ β⁻¹_* = β̄⁻¹_* ∘ q'_*`, since
`β⁻¹ ≫ q = q' ≫ β̄⁻¹` follows from `q ≫ β̄ = β ≫ q'`. Set

`χ₁ = centerImage ṡ ∘ β⁻¹_*`, and `χ = χ₁ · (centerImage ṡ')⁻¹`.

* **`x` fixes `g s g⁻¹`.** From `g 𝓗 g⁻¹ = 𝓗'` one gets `𝓗 = g⁻¹ 𝓗' g`, so `x ∈ Ĥ'` gives
  `g⁻¹ x g ∈ Ĥ`. By the field `dual_eq` of the endoscopic datum, `Ĥ` is the connected component of
  the identity in the centralizer of `s` in `Ĝ`, so `g⁻¹ x g` commutes with `s`. Hence
  `x (g s g⁻¹) x⁻¹ = g s g⁻¹`.
* **`g s g⁻¹ = jH'(χ₁ ∘ p')`.** By `IsPinnedProjection.map_iso` and `β⁻¹_* ∘ β_* = id`, the dual
  torus element `centerImage ṡ ∘ p` equals `(χ₁ ∘ p') ∘ e_*`. Then
  `g s g⁻¹ = x g jH(centerImage ṡ ∘ p) g⁻¹ x⁻¹ = jH'(χ₁ ∘ p')` by the conjugation condition of
  `IsDualToConjugation`.
* **`χ` is `Γ`-fixed.** `β⁻¹_*` is Galois equivariant (`algebraicFundamentalGroupMap`), and
  `centerImage ṡ`, `centerImage ṡ'` are Galois fixed (`centerImage_isGaloisFixedCenter`).
* **`χ` is trivial on the torsion of `π₁(H')_Γ`.** Let `n m ∈ I π₁(H')` with `n ≠ 0`. By
  `augmentationRed_le_ker_toYbarPlusRed` (module `Langlands.Endoscopy.Rigid.CenterImageProof`),
  `n` kills the class of `q'_* m` in `π₁(H̄')/I π₁(H')`, so this class is torsion. The last
  condition of `IsRefinedIsomorphism` gives `ṡ'(q'_* m) = ṡ(β̄⁻¹_* q'_* m) = ṡ(q_* β⁻¹_* m)`,
  which is `χ₁(m)`; so `χ(m) = 1`. Thus `IsInFixedIdentityComponent χ`.
* **Conclusion.** `χ₁ = χ · centerImage ṡ'`, so
  `g s g⁻¹ = jH'(χ ∘ p') · jH'(centerImage ṡ' ∘ p') = jH'(χ ∘ p') · s'`. The conditions
  `g ∈ Ĝ` and `g 𝓗 g⁻¹ = 𝓗'` are shared by both notions of isomorphism, and
  `IsEndoscopicIsomorphism` holds with the projection `p'`, the character `χ` and `z = 1`.

The proof follows the outline of `Langlands/Endoscopy/Rigid/RefinedDatumStatement.md`, except that
it shows directly that `χ` lies in `Z(Ĥ')^{Γ,∘}` instead of forming `β̄(ṡ) ṡ'⁻¹` as an element of
`Z(Ĥ̄')⁺` and applying `CenterImageStatement`. The argument uses neither the condition
`ζ.hom ≫ XH.z ≫ β.hom = ζ'.hom ≫ XH'.z` of `IsRefinedIsomorphism` nor the fields `dualGroup`,
`endoscopic`, `dualTori` and `center` of `IsRefinedEndoscopicDatum`: it needs only the field
`image` of the two data and the other conditions of `IsRefinedIsomorphism`.
