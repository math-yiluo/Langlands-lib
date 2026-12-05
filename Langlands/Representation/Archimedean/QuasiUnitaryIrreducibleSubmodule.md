# Irreducible submodules of quasi-unitary `(𝔤, K)`-modules

Module `Langlands.Representation.Archimedean.QuasiUnitaryIrreducibleSubmodule`.

## Setting

`V` is a complex inner-product space (no completeness is assumed), `ρ` a representation of a
group `K` on `V` and `π : L →ₗ⁅ℂ⁆ Module.End ℂ V` an action of a complex Lie algebra `L`.
Stable and irreducible subspaces are the Library's `PlaceComponent.IsStable` and
`PlaceComponent.IsIrreducible` (module `Langlands.Automorphic.CuspidalArchimedeanPlaceComponent`):
a subspace is stable if it is preserved by every `ρ k` and every `π X`, and irreducible if it
is nonzero, stable, and has no stable subspaces other than `0` and itself.

## Contents

* `intertwinersInto ρ d τ U`: the linear maps `T : ℂ^d → V` with `T (τ k *ᵥ x) = ρ k (T x)`
  for all `k`, `x`, and with values in the subspace `U`. It is a subspace of
  `gkIntertwiners ρ d τ` (module `Langlands.Representation.Archimedean.GKModule`).
* `inner_apply_eq_zero_of_forall_inner_eq_zero`: if each `ρ k` multiplies the inner product
  by a constant (`⟪ρ k u, ρ k w⟫ = c_k ⟪u, w⟫`) and `M` is `ρ`-stable, then `ρ k` maps
  vectors orthogonal to `M` to vectors orthogonal to `M` (write `m = ρ k (ρ k⁻¹ m)`).
* `starProjection_apply_comm`: under the same hypothesis, the orthogonal projection onto a
  `ρ`-stable subspace with an orthogonal projection commutes with every `ρ k`.
* `exists_isIrreducible_of_quasiUnitary`: suppose

  1. every vector of `V` is `K`-finite (`FiniteVectors.IsFiniteVector ρ v`);
  2. each `ρ k` multiplies the inner product by a constant;
  3. a set `S` spanning `L` over `ℂ` consists of elements `X` with
     `⟪π X u, w⟫ + ⟪u, π X w⟫ = c_X ⟪u, w⟫` for all `u, w`;
  4. for some `d` and some `τ : K →* Matrix (Fin d) (Fin d) ℂ`, the space
     `gkIntertwiners ρ d τ` is finite-dimensional and nonzero.

  Then `V` has an irreducible `(ρ, π)`-stable subspace `W`.

No continuity of `τ` is required here; the admissibility of a `(𝔤, K)`-module, which
quantifies over continuous `τ`, enters only through hypothesis 4.

## Proof of `exists_isIrreducible_of_quasiUnitary`

Write `I U = intertwinersInto ρ d τ U`; every `I U` is finite-dimensional, and `I V` is the
whole intertwiner space, which is nonzero.

1. Choose (by `Nat.find`) a stable subspace `U₀` with `I U₀ ≠ 0` and `dim I U₀` least among
   all stable subspaces with nonzero intertwiner space.
2. Let `U₁` be the smallest stable subspace containing the images of all `T ∈ I U₀`
   (the intersection of all such stable subspaces). Then `U₁ ≤ U₀` and `I U₁ = I U₀`, and
   `U₁ ≠ 0` because some `T ∈ I U₀` is nonzero.
3. Let `W ≤ U₁` be stable. If `I W = 0`, then `W` is orthogonal to the image of every
   `T ∈ I U₀`: for `u ∈ W`, the orbit span `M` of `u` is finite-dimensional (hypothesis 1),
   stable and contained in `W`, so composing `T` with the orthogonal projection onto `M`
   gives an intertwiner (`starProjection_apply_comm`) with values in `W`, hence zero; so
   `⟪u, T x⟫ = ⟪P_M u, T x⟫ = ⟪u, P_M T x⟫ = 0`. The orthogonal complement of `W` inside
   `U₁` is then stable: under `ρ` by `inner_apply_eq_zero_of_forall_inner_eq_zero`, and
   under `π X` for `X ∈ S` by hypothesis 3 (`⟪π X x, u⟫ = c_X ⟪x, u⟫ − ⟪x, π X u⟫ = 0`), hence
   under all of `L` since the elements preserving it form a subspace containing `S`. It
   contains the images of all `T ∈ I U₀`, so it contains `U₁ ⊇ W`, and every `u ∈ W` has
   `⟪u, u⟫ = 0`: `W = 0`.
4. If `I W ≠ 0`, then `dim I W ≥ dim I U₀ = dim I U₁` by minimality, and `I W ≤ I U₁`, so
   `I W = I U₁ = I U₀`; therefore `W` contains the images of all `T ∈ I U₀`, and `W = U₁`
   by the minimality of `U₁`.

So `U₁` is irreducible.

## Origin

This is the standard argument showing that an admissible `(𝔤, K)`-module carrying an
invariant positive definite Hermitian form has irreducible submodules (orthogonal
complements of submodules are submodules); compare Wallach, *Real reductive groups I*
(1988), §3.4, where the `K`-finite vectors of irreducible unitary representations are
studied. The version here allows each `ρ k` and each `π X` to preserve the form only up to a
scalar, as happens for a reductive group whose split centre acts by a non-unitary
character.
