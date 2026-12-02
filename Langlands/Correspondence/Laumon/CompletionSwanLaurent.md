# The completion Swan conductor as the Swan conductor of a Laurent series point

Module `Langlands.Correspondence.Laumon.CompletionSwanLaurent`, namespace
`Langlands.Henniart.Laumon`.

## Setting

`C` is an integral scheme with function field `K = K(C)` and separable closure `K^sep`, `W` a
nonempty open of `C`, and `Q` an ideal of the integral closure of `Γ(C, W)` in `K^sep` (a place
of `K^sep`). Its decomposition field `K_Q = placeDecompositionField C W Q` is the fixed field of
the stabilizer of `Q`. For a nonempty open `U` of `C`, `henselianPoint C U W Q` is the point
`Spec K_Q → Spec K → U` (module `BoundaryMonodromy`). The local monodromy
`boundaryMonodromy C U ℓ W F Q` of a lisse `ℓ`-adic sheaf `F` on `U` is the monodromy of the
pullback of `F` along this point, a representation of `Gal(K^sep/K_Q)`.

A completion datum `D : PlaceCompletionDatum C W Q` (module `EulerPoincare`) consists of a
finite field `κ`, a dense embedding `ι₀ : K_Q → κ((t))`, an extension `ι : K^sep → κ((t))^sep`,
and an isomorphism `φ : Gal(κ((t))^sep/κ((t))) ≃ Gal(K^sep/K_Q)` with `ι ∘ φ(σ) = σ ∘ ι`.
`completionSwan U ℓ F D` is the Swan conductor `s(V)` of G. Laumon, *Transformation de
Fourier, constantes d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65
(1987), (2.1.2.5), p. 152 (`ladicSwan`), of the local monodromy, read on the absolute Galois
group of `κ((t))` through `φ⁻¹`.

This module shows that the same number is the Swan conductor of the monodromy of the pullback
of `F` to the point `Spec κ((t)) → U` defined by `D`. So `completionSwan` depends on the datum
only through that point.

## Declarations

- `PlaceCompletionDatum.laurentPoint D U : Spec κ((t)) → U` (a definition) is the spectrum of
  `ι₀` followed by `henselianPoint C U W Q`.
- `PlaceCompletionDatum.laurentPoint_ι`: followed by the inclusion `U → C`, this point is the
  spectrum of `ι₀|_K : K → κ((t))` followed by the generic point `Spec K → C`. Unfold
  `henselianPoint` and use that `curveGenericPoint C U` followed by `U → C` is the generic point
  of `C` (`curveGenericPoint_ι`).
- `boundaryMonodromyLaurentEquiv U ℓ F D` (a definition): an equivalence between the local
  monodromy at `Q`, restricted along `φ`, and the monodromy of `F.upperStar ℓ (D.laurentPoint U)`
  as a representation of `Gal(κ((t))^sep/κ((t)))`. Let `G` be the pullback of `F` to `Spec K_Q`.
  View `κ((t))` and `κ((t))^sep` as `K_Q`-algebras through `ι₀`, so that `ι` is a `K_Q`-algebra
  map. The stalk comparison `fieldMonodromyBaseChange ι G` (module `FieldMonodromyBaseChange`)
  identifies the stalk of `G` with the stalk of its pullback to `Spec κ((t))`. Since
  `ι (φ(g) a) = g (ι a)`, `fieldMonodromyBaseChange_commutes` shows that it intertwines
  `φ(g)` with `g`. This gives an equivalence with the monodromy of the pullback of `G` along
  `Spec κ((t)) → Spec K_Q`. That pullback is isomorphic to `F.upperStar ℓ (D.laurentPoint U)` by
  the composition isomorphism of pullbacks (`adicUpperStarComp`), and the monodromy functor
  carries the isomorphism to an equivalence.
- `completionSwan_eq_ladicSwan_laurentPoint`: `completionSwan U ℓ F D` equals
  `ladicSwan (MonoidHom.id _)` of the monodromy of `F.upperStar ℓ (D.laurentPoint U)`. By
  `ladicSwan_comp_mulEquiv` (module `CompletionSwanTransport`), `ladicSwan` along `φ⁻¹` of the
  local monodromy equals `ladicSwan` along `φ⁻¹ ∘ φ = id` of its restriction along `φ`. Then
  `ladicSwan_eq_of_equiv` (module `LocalTermsSwan`) with `boundaryMonodromyLaurentEquiv`
  concludes.

## Axioms

The declarations of this module use only `propext`, `Classical.choice` and `Quot.sound`.
