# Lifting specialization chains along generalizing maps

This module lifts chains of generizations along generalizing maps of topological spaces. It
applies the lifting to the projection `X ×_S T ⟶ X` when `T ⟶ S` factors as a flat morphism
followed by a preimmersion, for chains lying over the image of the preimmersion. It contains
no `sorry` and no new axioms.

## Mathematical content

Write `y ⤳ y'` when `y'` lies in the closure of `y`. A continuous map `f : X → Y` is
*generalizing* (Mathlib's `GeneralizingMap`) if for every `x` and every generization
`y ⤳ f x` there is a generization `x' ⤳ x` with `f x' = y`.

**Lifting along a generalizing map.** Let `y 0, y 1, …, y m` be points of `Y` with
`y (i + 1) ⤳ y i`, and let `x₀` be a point with `f x₀ = y 0`. Then there are points
`x 0 = x₀, x 1, …, x m` with `f (x i) = y i` and `x (i + 1) ⤳ x i`. One lifts one step at a
time: having lifted `y i` to `x i`, apply the generalizing property to `y (i + 1) ⤳ f (x i)`.

**The geometric fibre over a point.** Let `f : X ⟶ S`, let `g : S' ⟶ S` be a preimmersion
and `h : T ⟶ S'` flat. The projection `X ×_S T ⟶ X` along `h ≫ g` is the composite of

- the isomorphism `X ×_S T ≅ (X ×_S S') ×_{S'} T` (Mathlib's `pullbackLeftPullbackSndIso`),
- the projection `(X ×_S S') ×_{S'} T ⟶ X ×_S S'`, a base change of the flat morphism `h`,
  hence flat and therefore generalizing (`Flat.generalizingMap`), and
- the projection `X ×_S S' ⟶ X`, a base change of the preimmersion `g`, hence a topological
  embedding with image `f⁻¹ (g (S'))` (`Scheme.Pullback.range_fst`).

A chain of generizations in `X` lying in `f⁻¹ (g (S'))` therefore comes from a chain in
`X ×_S S'`, which lifts along the flat projection from any preimage of its first point.

In the application in `NeronIsogenyFactorImageDimensionProof`, `S` is the spectrum of a
discrete valuation ring, `g` is the closed point `Spec κ ⟶ S` of its residue field and `h` is
`Spec Ω ⟶ Spec κ` for a field extension `Ω` of `κ` (flat, as every module over a field is
flat). Chains in the special fibre of `X` then lift to the geometric special fibre
`X ×_S Spec Ω`. These are standard facts (flat morphisms are generalizing; the description of
the fibres of a base change); the module combines them in the form used there.

## Declarations

Namespace `Langlands.AlgebraicGeometry.SpecializationChain`.

- `exists_lift_of_generalizingMap hf y hspec x₀ hx₀`: for `hf : GeneralizingMap f`,
  `y : Fin (m + 1) → Y` with `y i.succ ⤳ y i.castSucc` for all `i : Fin m`, and `f x₀ = y 0`,
  a map `x : Fin (m + 1) → X` with `x 0 = x₀`, `f (x i) = y i` for all `i`, and
  `x i.succ ⤳ x i.castSucc` for all `i : Fin m`.
- `exists_lift_pullback_fst f g h y hy hspec x₀ hx₀`: for schemes with
  `[IsPreimmersion g]` and `[Flat h]`, `y : Fin (m + 1) → X` with `f (y i) ∈ Set.range g` for all
  `i` and `y i.succ ⤳ y i.castSucc`, and a point `x₀` of `pullback f (h ≫ g)` with
  `pullback.fst f (h ≫ g) x₀ = y 0`, a map `x : Fin (m + 1) → pullback f (h ≫ g)` with
  `x 0 = x₀`, `pullback.fst f (h ≫ g) (x i) = y i` for all `i`, and
  `x i.succ ⤳ x i.castSucc` for all `i : Fin m`.

## Proofs

`exists_lift_of_generalizingMap` is by induction on `m`. For `m = 0` the constant map `x₀`
works. For the step, lift the truncated chain `y ∘ Fin.castSucc` to `x`; the last point
`y (Fin.last (m + 1))` is a generization of `y (Fin.last m) = f (x (Fin.last m))`, so `hf` gives
`x'` with `x' ⤳ x (Fin.last m)` and `f x' = y (Fin.last (m + 1))`. The lifted chain is
`Fin.snoc x x'`, and the three properties are checked with `Fin.lastCases`.

`exists_lift_pullback_fst`: let `ι = pullback.fst f g`, an embedding
(`Scheme.Hom.isEmbedding` for a preimmersion), and let `q` be the composite of
`(pullbackLeftPullbackSndIso f g h).inv` with `pullback.fst (pullback.snd f g) h`. Then
`q ≫ ι = pullback.fst f (h ≫ g)` (`pullbackLeftPullbackSndIso_inv_fst`). By
`Scheme.Pullback.range_fst` every `y i` is `ι (w i)` for some `w i`. Specializations transfer
along the embedding, so `w` is a chain of generizations, and `q x₀ = w 0` by injectivity of
`ι`. The morphism `q` is flat (a base change of `h` composed with an isomorphism), so
`Flat.generalizingMap q` and the first lemma lift `w` to `x` with `x 0 = x₀`. Finally
`pullback.fst f (h ≫ g) (x i) = ι (q (x i)) = ι (w i) = y i`.
