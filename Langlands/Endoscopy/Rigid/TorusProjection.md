# Canonical projections from cocharacters of maximal tori to `π₁`

Module: `Langlands.Endoscopy.Rigid.TorusProjection`, namespace `Langlands.Endoscopy.Rigid`.

Let `F` be a field with separable closure `K` and `H` a connected reductive group over `F`. The
algebraic fundamental group `π₁(H)` is presented in the Library by the chosen presentation
`chosenChoice F H hH` (Kaletha–Prasad, *Bruhat–Tits theory: a new approach*, Construction 11.3.1),
and for a maximal torus `j : T → H` a *canonical projection* `p : X_*(T_K) → π₁(H)`
(`IsTorusProjection`) is a map induced by some conjugation `Int(g)`, `g ∈ H(K)`, carrying `j(T_K)`
onto the torus of the chosen presentation. The canonical projection `p₀` from the cocharacters
of the torus of a splitting `d` (`IsPinnedProjection`) is defined the same way. This module
proves that these projections are well defined and natural, using the canonical comparisons
`algebraicFundamentalGroupComparison` (Construction 11.3.1: the comparison between two
presentations is induced by every geometric conjugator) and the induced maps
`algebraicFundamentalGroupMap` (Kaletha–Prasad, Lemma 11.3.6). It then identifies the element
`ṡ_S = ṡ_{γ,δ}` of Kaletha's factor (5.1) on cocharacters of `S` with the image `s_T` of `s` in
`T̂` used by Langlands–Shelstad (T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann.
of Math. 184 (2016), §5.3; R. Langlands and D. Shelstad, *On the definition of transfer factors*,
Math. Ann. 278 (1987), §3.2).

## Projections of maximal tori

- `torusChoice hH j hj`: the presentation of `π₁(H)` built on the maximal torus `j`, with the
  derived subgroup and simply connected cover of the chosen presentation.
- `IsTorusProjection.eq_comparison`: a canonical projection is the quotient map of
  `torusChoice hH j hj` followed by the canonical comparison with the chosen presentation. The
  conjugator `(g, e)` of the projection is a geometric conjugation between the two
  presentations, and the comparison statement says the comparison is induced by every such
  conjugation.
- `IsTorusProjection.unique`: hence the canonical projection of a maximal torus does not depend
  on the conjugator.
- `commGroupSchemeGrpIso e`: an isomorphism of commutative group schemes as an isomorphism of
  the underlying group schemes.
- `IsTorusProjection.isMaximalTorus`: a homomorphism `j : T → H` that admits a canonical
  projection is a maximal torus. Over `K`, `j_K = e ≫ i_K ≫ Int(g)⁻¹` for the torus `i` of the
  chosen presentation; `i_K` is a maximal torus (`maximalTorusBaseChange`), hence so is `j_K`.
  Closed immersions descend along the fpqc morphism `Spec K → Spec F`, so `j` is a closed
  subgroup, and `IsMaximalTorus.of_baseChange` concludes.
- `IsTorusProjection.map`: naturality. If `j ≫ ψ = φ ≫ j'` for maximal tori `j : T → H`,
  `j' : T' → H'`, a homomorphism of tori `φ : T → T'` and a homomorphism `ψ : H → H'`, then
  `p'(φ_* ν) = π₁(ψ)(p(ν))`, where `π₁(ψ)` is `fundamentalGroupMap`. Proof: on the presentations
  built on `j` and `j'`, the induced map sends the class of `ν` to the class of `φ_* ν`, because
  `j ≫ ψ` factors through `j'` by `φ` (a torus factorization in the sense of `IsInducedMap`).
  The induced maps are compatible with the comparisons (last clause of
  `AlgebraicFundamentalGroupMapStatement`), and the comparisons are bijective, compose, and are
  the identity on a presentation compared with itself.
- `IsPinnedProjection.eq_torusProjection`: if `e_H : T̄_K ≅ T_K` from the torus of the splitting
  `d` is induced by conjugation by `h ∈ H(K)` (`IsConjugatingIso d j h e_H`), then
  `p₀(μ) = p(e_H ∘ μ)`. The isomorphism `e_H` is also induced by conjugation at the level of
  group schemes (`IsConjugatingIso.groupHom_comp_baseChange_eq`). With the conjugator `(g, e)` of
  `p₀`, the pair `(g h⁻¹, e_H⁻¹ ≫ e)` is a geometric conjugation from `torusChoice` to the
  chosen presentation (`innerIso_mul_hom`), and `IsTorusProjection.eq_comparison` concludes.

## The refined element on the torus of (5.1)

- `IsTransportedRefinement.apply_mk_latticeMap`: let `ṡ ∈ Z(Ĥ̄)⁺` and let `ṡ_S ∈ [Ŝ̄]⁺` be its
  image for `j̄ : S̄ → H̄` (`IsTransportedRefinement`). Let `iH : T_H → H` be a maximal torus and
  `f : T_H → S` an isomorphism with `f ≫ q_S ≫ j̄ = iH ≫ q_H`. Let `e_H` be induced by
  conjugation in `H(K)` from the torus of the splitting `dH`, `p₀` a pinned projection, and
  `s_T` a character of `X_*(S_K)` with
  `pinnedCenter p₀ (centerImage s) = s_T ∘ (f ∘ e_H)_*` (`cocharacterTransport`). Then
  `ṡ_S(q_* λ) = s_T(λ)` for every `λ ∈ X_*(S_K)`.

  In Langlands–Shelstad's admissible data (`IsQuasiSplitChoice`), the hypothesis on `s_T`
  follows from `dualTorus_eq` and `sT`, together with the clause `image` of
  `IsRefinedEndoscopicDatum` and the injectivity of the dual torus embedding `jH`.

  Proof: write `λ = f ∘ e_H ∘ μ`. Then `s_T(λ)` is `centerImage s` at `p₀(μ)`, which is
  `ṡ` at the class of `π₁(q_H)(p_H(e_H ∘ μ))` for a canonical projection `p_H` of `iH`
  (`IsPinnedProjection.eq_torusProjection`). By naturality (`IsTorusProjection.map` for
  `φ = f ≫ q_S`, `ψ = q_H`), `π₁(q_H)(p_H(e_H ∘ μ)) = p̄(q_* λ)` for the projection `p̄` of `j̄`,
  which is a maximal torus by `IsTorusProjection.isMaximalTorus`. The definition of `ṡ_S` then
  gives `ṡ_S(q_* λ)`.
