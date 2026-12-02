# Relative dimension from first-order lifts

This module proves that the relative dimension of a smooth morphism at a point can be read
off from the first-order lifts of the point. It is an internal derivation from Mathlib.
It uses the classical description of tangent vectors as derivations (equivalently, as
linear forms on the module of Kähler differentials) and a Yoneda argument that turns a
natural bijection of sets into a linear isomorphism.

All declarations are in the namespace `Langlands.AlgebraicGeometry.FirstOrderLifts`.
Throughout, `κ` is a field and `κ ⊕ κᵏ` denotes Mathlib's trivial square-zero extension
`TrivSqZeroExt κ (Fin k → κ)`: the ring `κ × κᵏ` with `(a, v)(b, w) = (ab, aw + bv)`.

## Main theorem

`relativeDimension_eq_finrank`. Let `f : X ⟶ S` be a morphism of schemes and
`p : Spec κ ⟶ X` a point with values in a field `κ`. Let `U ⊆ S` and `V ⊆ X` be affine opens
with `V ≤ f⁻¹ U` (witness `e`), and assume the image of `p` lies in `V`. Assume that the ring
map `f.appLE U V e : Γ(S, U) → Γ(X, V)` is standard smooth of relative dimension `m`
(Mathlib's `RingHom.IsStandardSmoothOfRelativeDimension m`). Let `W` be a finite-dimensional
`κ`-vector space, and suppose given, for every `k`, a bijection

`Θ k : Lift f p k ≃ (W →ₗ[κ] κᵏ)`

such that for every `κ`-linear map `h : κᵏ → κˡ` and every lift `g`,
`Θ l (Lift.map f p h g) = h ∘ₗ Θ k g`. Then `m = dim_κ W`.

Here `Lift f p k` is the set of morphisms `g : Spec (κ ⊕ κᵏ) ⟶ X` with
`Spec (fst) ≫ g = p` and `g ≫ f = Spec (const) ≫ p ≫ f`. That is, `g` restricts to `p` on
the closed point `Spec κ` and lies over the constant first-order extension of the point
`p ≫ f` of `S`. `Lift.map f p h g` is the composite `Spec (TrivSqZeroExt.map h) ≫ g`.

The naturality hypothesis cannot be dropped. Without it a bijection between `Lift f p 1` and
the dual of `W` says nothing about dimensions when `κ` is infinite, since every
finite-dimensional `κ`-vector space has the cardinality of `κ` unless it is zero.

## Proof

1. **A Yoneda argument** (`eq_finrank_of_natural`). Suppose
   `Φ k : (Fin m → κᵏ) ≃ (W →ₗ[κ] κᵏ)` is natural in linear maps `h : κᵏ → κˡ`, that is,
   `Φ l (h ∘ c) = h ∘ₗ Φ k c`. Let `c₀ : Fin m → κᵐ` be the standard basis and
   `u := Φ m c₀ : W → κᵐ`. A tuple `c : Fin m → κ¹` is the image of `c₀` under the linear
   map `T_c := Fintype.linearCombination κ c : κᵐ → κ¹`. So naturality gives
   `Φ 1 c = T_c ∘ₗ u`. The right-hand side is linear in `c`, so `Φ 1` is a linear
   isomorphism `(Fin m → κ¹) ≃ₗ (W →ₗ[κ] κ¹)`. Comparing dimensions gives `m = dim W`.

2. **Algebraic lifts are derivations.** For an `R`-algebra `A` with a ring map `A → κ`,
   `AlgLift κ R A k` is the set of ring maps `ψ : A → κ ⊕ κᵏ` whose first component is
   `A → κ` and which send `algebraMap R A r` to the constant `inl (algebraMap R κ r)`.
   `AlgLift.map h` composes with `TrivSqZeroExt.map h`. The second component of `ψ` is an
   `R`-derivation `A → κᵏ` (`AlgLift.derivation`), and conversely every derivation `D`
   gives the lift `a ↦ (algebraMap A κ a, D a)` (`AlgLift.ofDerivation`). These are inverse
   (`AlgLift.derivationEquiv`).

3. **Coordinates.** Given a basis `b : Fin m → Ω[A⁄R]` of the Kähler differentials,
   `AlgLift.coordEquiv b k : AlgLift κ R A k ≃ (Fin m → κᵏ)` sends a lift to the values
   of the `A`-linear map `Ω[A⁄R] → κᵏ` of its derivation on the basis vectors. It is the
   composite of `AlgLift.derivationEquiv`, Mathlib's
   `KaehlerDifferential.linearMapEquivDerivation` and `Module.Basis.constr`. The lemma
   `AlgLift.coordEquiv_map` proves that these coordinates are natural:
   `coordEquiv b l (AlgLift.map h ψ) i = h (coordEquiv b k ψ i)`.

4. **Geometric lifts are algebraic lifts.** The ring maps `fstMap κ k : κ ⊕ κᵏ → κ`,
   `constMap κ k : κ → κ ⊕ κᵏ` and `tangentMap κ h : κ ⊕ κᵏ → κ ⊕ κˡ` are the morphisms of
   `CommRingCat` used above. The lemmas `constMap_fstMap`, `tangentMap_fstMap` and
   `constMap_tangentMap` record their identities. The instance
   `isNoetherianRing_trivSqZeroExt` records that `κ ⊕ κᵏ` is noetherian; it is
   finite-dimensional over `κ`. `range_specMap_fstMap` proves that `Spec (fstMap κ k)` is
   surjective: the kernel of the projection consists of elements of square zero. Hence
   every lift `g` has the same image as `p` (`Lift.range_subset`), so `g` factors through
   the open immersion `hV.fromSpec : Spec Γ(X, V) ⟶ X`. Since `Spec` is fully faithful, `g`
   is `Spec` of a unique ring map `Γ(X, V) → κ ⊕ κᵏ` (`Lift.ringHom`). With the algebra
   structures given by `f.appLE U V e` and by the ring map `Γ(X, V) → κ` of `p`
   (hypotheses `hφ` and `hp`), this gives the bijection
   `Lift.algLiftEquiv : Lift f p k ≃ AlgLift κ Γ(S, U) Γ(X, V) k`. The two conditions on a
   lift match the two conditions on an algebraic lift; for the second condition the module
   uses `specMap_fromSpec_comp`, which moves the chart `U` of the base past `f`.
   `Lift.algLiftEquiv_symm_map` proves that the bijection is natural in `h`.

5. **Kähler bases of standard smooth algebras** (`standardSmooth_kaehlerBasis`). If `A` is
   standard smooth of relative dimension `m` over `R`, then `Ω[A⁄R]` has a basis indexed by
   `Fin m`. This is Mathlib's basis `Algebra.SubmersivePresentation.basisKaehler` of a
   submersive presentation `P`, reindexed. Its index set is the complement of the range of
   `P.map`, which has cardinality `m` because `P.map` is injective and `P` has
   dimension `m`.

6. **Assembly.** In `relativeDimension_eq_finrank` the proof equips `Γ(X, V)` with the
   `Γ(S, U)`-algebra structure of `f.appLE U V e` and chooses a Kähler basis `b`
   (step 5). The point `p` factors through `hV.fromSpec`, which gives a ring map
   `Γ(X, V) → κ`. The composite bijections
   `(Fin m → κᵏ) ≃ AlgLift … k ≃ Lift f p k ≃ (W →ₗ[κ] κᵏ)` (steps 3, 4 and `Θ`) are natural
   in `h`, by `AlgLift.coordEquiv_map`, `Lift.algLiftEquiv_symm_map` and the hypothesis on
   `Θ`. Step 1 then gives `m = dim W`.

## Mathematical background

Steps 2–4 are the standard identification of the tangent space of `X` over `S` at a
`κ`-point with `Hom_κ(p^* Ω_{X/S}, κ)`, and of first-order lifts with coefficients in a
`κ`-vector space `I` with `Hom_κ(p^* Ω_{X/S}, I)`. The module states it in the form needed
for a moduli problem known only through its functor of points. The hypothesis is a natural
bijection of sets of lifts, as a deformation-theoretic computation provides it, not a linear
isomorphism.
