import Langlands.Stabilization.Geometric.GeometricForms
import Langlands.Stabilization.Geometric.UnramifiedLeviTransfer

/-!
# Independence of the stable distributions from the hyperspecial subgroups

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VI.5.2,
property (1) (printed p. 694): for quasisplit `G` without twist, a finite set `V ⊇ V_ram` and a
stable semisimple class `𝒪` in `G(F_V)`, the stable distribution `SA^G(V, 𝒪)` depends only on
the `G_AD(F_v)`-conjugacy classes of the hyperspecial subgroups `K_v`, `v ∉ V`. This module states
the property for the ordinary coefficients of J. Arthur, *A stable trace formula I. General
expansions* (2002).

For a family of hyperspecial subgroups the distribution `SA^G(V, 𝒪)` is, on the semisimple part
`p` of `𝒪`, the residual block `A^G(V, 𝒪) - Σ_{G' ≠ G} ι(G, G') (SA^{G'})^G` of the coefficient
families attached to the family. Two permitted families are compared through:

* the expression (8.1) `r^G_M(ℓ) = Σ_k Δ_{K∩M}(ℓ, k) r^G_M(k)` for each family on `S ∖ V`, with
  the transport `k ↦ τ k` of classes between the two families (STF I, p. 105);
* the expansion of the stable coefficients `b^G(δ)` on `V` in terms of coefficients on a large
  set `S ⊇ V` shared by the two families and of the functions `s^G_M` of Proposition 8.1 (STF I,
  Proposition 10.3(b), with (8.7));
* Global Theorem 1′(b) on `V` for each family: `b^G(δ)` vanishes off the stable basis.
-/

noncomputable section

open Langlands.Global

universe u v w r u' v' w' x

namespace Langlands.Stabilization.Geometric

namespace UnramifiedLeviSystem

/-- The unramified Levi data with the function `r^G_M(ℓ)` of (8.1) replaced by `t`: the data of a
second family of hyperspecial subgroups on `S ∖ V`. All other data of `X` do not depend on the
hyperspecial subgroups. -/
abbrev withTransferred (X : UnramifiedLeviSystem.{u,v,w}) (t : ∀ p, X.endo p → ℂ) :
    UnramifiedLeviSystem.{u,v,w} :=
  { X with transferred := t }

/-- The expression (8.1) of `r^G_M(ℓ)` for one family of hyperspecial subgroups `K^V_S` on
`S ∖ V`, in good position relative to `M` (STF I, §8, p. 105). -/
structure Expansion (X : UnramifiedLeviSystem.{u,v,w}) where
  /-- The bounded classes `K(M^V_S)`. -/
  classes : X.Pair → Type v
  /-- The normalized transfer factor `Δ_{K^V_S, M}(ℓ, k)`. -/
  factor : ∀ p, X.endo p → classes p → ℂ
  /-- The unramified weighted orbital integral `r^G_M(k) = J_M(σ^V_S(k), u^V_S)`. -/
  weighted : ∀ p, classes p → ℂ
  /-- (8.1): `r^G_M(ℓ) = Σ_k Δ_{K^V_S, M}(ℓ, k) r^G_M(k)`. -/
  transferred_eq : ∀ p l, X.transferred p l = ∑ᶠ k, factor p l k * weighted p k

end UnramifiedLeviSystem

/-- Arthur's remark after (8.1) (STF I, §8, p. 105), for two families of hyperspecial subgroups
on `S ∖ V` related by a transport of classes, and its consequence for Proposition 8.1.

Let `E` give (8.1) for the first family, and `E'` give (8.1) for a second family, whose function
`r^G_M(ℓ)` is `t`. Let `τ` identify the classes of the second family with those of the first,
with `Δ'(ℓ, k) = Δ(ℓ, τ k)` and `r'(k) = r(τ k)`. Then `t` is the function `r^G_M(ℓ)` of the first
family, and the functions `s^G_M` of the two families coincide. -/
def UnramifiedTransportStatement : Prop :=
  ∀ (X : UnramifiedLeviSystem.{u,v,w}) (t : ∀ p, X.endo p → ℂ) (E : X.Expansion)
    (E' : (X.withTransferred t).Expansion) (τ : ∀ p, E'.classes p ≃ E.classes p),
    (∀ p l k, E'.factor p l k = E.factor p l (τ p k)) →
    (∀ p k, E'.weighted p k = E.weighted p (τ p k)) →
    t = X.transferred ∧ (X.withTransferred t).stableFunction = X.stableFunction

/-- MW VI.5.2(1) in the specialization of VI.5.5: for two permitted families of hyperspecial
subgroups outside `V`, conjugate place by place under `G_AD(F_v)`, the distributions
`SA^G(V, 𝒪)` on a semisimple part `p` coincide.

The coefficient families `C₁` on `D₁` and `C₂` on `D₂` belong to the two families. Their residual
blocks `A^G(V, 𝒪) - Σ_{G' ≠ G} ι(G, G') (SA^{G'})^G` on `p` are compared.

* `e` identifies the stable elements of the two bases in `p`, with the same stable
  distributions on the tests.
* `X` with `E` is the unramified Levi data on `S ∖ V` of the first family, and
  `X.withTransferred t` with `E'` that of the second. The transport `τ` relates them as in
  `UnramifiedTransportStatement`.
* The expansion of the stable coefficients `b^G(δ)` (STF I, Proposition 10.3(b) with (8.7)) holds
  for each family: `b^G(δ) = Σ_{M ∈ 𝓛} w_M Σ_ℓ b^M_ell(δ_M ℓ) s^G_M(ℓ)`, with the Levi subgroups
  `levi`, the weights `w_M = |W^M_0| |W^G_0|⁻¹`, the pairs `pairOf M = (G, M)`, the classes
  `ℓ ∈ cls δ M` of `L^V_ell(M, S)` and the coefficients `b^M_ell(δ_M ℓ) = bS δ M ℓ` on `S`. These
  are the same for the two families.
* Global Theorem 1′(b) holds on `V` for each family: the residual coordinates vanish off the
  stable basis. -/
def HyperspecialIndependenceStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {ζ : Z.Character} {V : Finset (Place F)} {T : GeometricTests ζ V}
    (D₁ D₂ : DistributionBasis ζ V T) (C₁ : CoefficientFamilies.{u,v,w,r} D₁)
    (C₂ : CoefficientFamilies.{u,v,w,r} D₂) (p : ζ.Part V)
    (e : {d : D₁.delta p // (⟨p, d⟩ : D₁.ΔE) ∈ D₁.Δ} ≃
      {d : D₂.delta p // (⟨p, d⟩ : D₂.ΔE) ∈ D₂.Δ}),
    (∀ d, (D₂.B p (e d).val).val = (D₁.B p d.val).val) →
    ∀ (X : UnramifiedLeviSystem.{u',v',w'}) (t : ∀ q, X.endo q → ℂ) (E : X.Expansion)
      (E' : (X.withTransferred t).Expansion) (τ : ∀ q, E'.classes q ≃ E.classes q),
    (∀ q l k, E'.factor q l k = E.factor q l (τ q k)) →
    (∀ q k, E'.weighted q k = E.weighted q (τ q k)) →
    ∀ {Λ : Type x} (levi : Finset Λ) (weight : Λ → ℂ) (pairOf : Λ → X.Pair)
      (cls : {d : D₁.delta p // (⟨p, d⟩ : D₁.ΔE) ∈ D₁.Δ} → ∀ M, Finset (X.stable (pairOf M)))
      (bS : {d : D₁.delta p // (⟨p, d⟩ : D₁.ΔE) ∈ D₁.Δ} → ∀ M, X.stable (pairOf M) → ℂ),
    (∀ d, C₁.residualCoordinates .orbital p d.val =
      ∑ M ∈ levi, weight M * ∑ l ∈ cls d M, bS d M l * X.stableFunction (pairOf M) l) →
    (∀ d, C₂.residualCoordinates .orbital p (e d).val =
      ∑ M ∈ levi, weight M *
        ∑ l ∈ cls d M, bS d M l * (X.withTransferred t).stableFunction (pairOf M) l) →
    (∀ d : D₁.delta p, (⟨p, d⟩ : D₁.ΔE) ∉ D₁.Δ → C₁.residualCoordinates .orbital p d = 0) →
    (∀ d : D₂.delta p, (⟨p, d⟩ : D₂.ΔE) ∉ D₂.Δ → C₂.residualCoordinates .orbital p d = 0) →
    ((C₁.invariantBlocks .orbital p) - (C₁.properSum .orbital p)).val =
      ((C₂.invariantBlocks .orbital p) - (C₂.properSum .orbital p)).val

/-- MW VI.5.2(1) for the ordinary coefficients: Arthur's remark after (8.1), with its
consequence for the functions `s^G_M`, and the independence of `SA^G(V, 𝒪)` from the choice of
`G_AD`-conjugate permitted hyperspecial subgroups. -/
def HyperspecialChoiceStatement : Prop :=
  UnramifiedTransportStatement.{u',v',w'} ∧ HyperspecialIndependenceStatement.{u,v,w,r,u',v',w',x}

end Langlands.Stabilization.Geometric
