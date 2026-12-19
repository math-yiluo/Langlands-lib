import Langlands.Endoscopy.Weighted.MatchingFibres
import Langlands.Endoscopy.Weighted.SurvivingTwists

/-! # The descent family of rational classes in a matching stable class

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, p. 152: the
family `ϕ(y, X) = exp(X) · yηy⁻¹`, for `y` in a set of representatives of
`M(F) \ Y_η / I_η` and `X` in a set of representatives of the
`M_{yηy⁻¹}(F)`-classes in the rational Lie class attached to `y`. The argument is
that of Waldspurger, *L'endoscopie tordue n'est pas si tordue*, §3.8, lemma.
-/

namespace Langlands.Endoscopy.Weighted

open TwistedConjugacy

universe u v w r i l

/-- The rational elements `Z` of the Lie algebra with `y⁻¹ • Z ∈ O`: the
rational Lie class at `yηy⁻¹` obtained by transporting the geometric class
`O` at `η`. It may be empty. -/
def transportedClass {G : Type u} {𝔤 : Type l} [Group G] [MulAction G 𝔤]
    (Γ : Type w) [Group Γ] [MulAction Γ 𝔤] (O : Set 𝔤) (y : G) : Set 𝔤 :=
  {Z | (∀ γ : Γ, γ • Z = Z) ∧ y⁻¹ • Z ∈ O}

/-- The point `exp(Z) · yηy⁻¹` of the twisted space. -/
def descentPoint {G : Type u} {X : Type v} {𝔤 : Type l} [Group G]
    (B : TwistedSpace G X) (exp : 𝔤 → G) (η : X) (y : G) (Z : 𝔤) : X :=
  B.left (exp Z) (B.conj y⁻¹ η)

/-- The rational points of `y A y⁻¹`, as a subgroup of the geometric group. -/
def rationalConjugate {G : Type u} {R : Type r} [Group G] [Group R] (j : R →* G)
    (A : Subgroup G) (y : G) : Subgroup G :=
  (rationalTwistSubgroup j A y).map j

/-- W4 §5.4, p. 152, with the lemma of [9] §3.8. `G` is the group of
geometric points with Galois action of `Γ`, `j` identifies `R` with the
rational points, `B` is the twisted space and `η` its base point. `I` and `N`
are `I_η = Z_M^θ M_η` and `M_η`, and `t` represents `M(F) \ Y_η / I_η`.
The Lie algebra `𝔤` carries the adjoint and Galois actions; `exp` is the
exponential on the domain `V`. `O` is the geometric class at `η`: one
`N`-orbit, preserved by `I`, and its points `Z` are strongly regular in the
sense `Z_M(exp(Z)η) ⊆ I_η`. `S y` represents the `M_{yηy⁻¹}(F)`-classes in
the rational class `transportedClass Γ O (t y)`. The locus consists of the
points `exp(Z) · yηy⁻¹` with `y ∈ Y_η` and `Z` in the rational class at `y`.

Then the members `ϕ(y, Z)`, indexed by the pairs `(y, Z)` with `Z ∈ S y`, form
a `DescentFamily` for the rational points of `M`, `I_{yηy⁻¹}` and
`M_{yηy⁻¹}`; within `M_{yηy⁻¹}(F)` the centralizer of `ϕ(y, Z)` is the
centralizer of `Z`; every member lies in the locus; and every point of the
locus is `M(F)`-conjugate to a member. -/
def DescentParametrizationStatement : Prop :=
  ∀ {G : Type u} {X : Type v} {Γ : Type w} {R : Type r} {Y : Type i} {𝔤 : Type l}
    [Group G] [Group Γ] [MulDistribMulAction Γ G] [Group R] [MulAction G 𝔤]
    [MulAction Γ 𝔤]
    (B : TwistedSpace G X) (j : R →* G) (M I N : Subgroup G) (η : X) (t : Y → G)
    (exp : 𝔤 → G) (V O : Set 𝔤) (S : Y → Set 𝔤) (locus : Set X),
    j.range = fixedGroup Γ G →
    N ≤ I → I ≤ M → (N.subgroupOf I).Normal → I ≤ B.centralizer η →
    TwistRepresentatives Γ M I t →
    (∀ (γ : Γ) (g : G) (Z : 𝔤), γ • (g • Z) = (γ • g) • (γ • Z)) →
    (∀ g : G, ∀ Z ∈ V, g • Z ∈ V) →
    (∀ g : G, ∀ Z ∈ V, exp (g • Z) = g * exp Z * g⁻¹) →
    Set.InjOn exp V →
    O ⊆ V →
    (∀ Z ∈ O, ∀ Z' ∈ O, ∃ n ∈ N, n • Z = Z') →
    (∀ a ∈ I, ∀ Z ∈ O, a • Z ∈ O) →
    (∀ Z ∈ O, B.centralizer (B.left (exp Z) η) ⊓ M ≤ I) →
    (∀ y, S y ⊆ transportedClass Γ O (t y)) →
    (∀ y, ∀ Z ∈ transportedClass Γ O (t y),
      ∃ Z' ∈ S y, ∃ n ∈ rationalConjugate j N (t y), n • Z' = Z) →
    (∀ y, ∀ Z ∈ S y, ∀ Z' ∈ S y, ∀ n ∈ rationalConjugate j N (t y), n • Z = Z' → Z = Z') →
    (∀ δ, δ ∈ locus ↔
      ∃ y ∈ twistLocus Γ M I, ∃ Z ∈ transportedClass Γ O y, δ = descentPoint B exp η y Z) →
    let ϕ : {q : Y × 𝔤 // q.2 ∈ S q.1} → X := fun q => descentPoint B exp η (t q.1.1) q.1.2
    DescentFamily B ((M.comap j).map j) (fun q => q.1.1) ϕ
        (fun y => rationalConjugate j I (t y)) (fun y => rationalConjugate j N (t y)) ∧
      (∀ q, B.centralizer (ϕ q) ⊓ rationalConjugate j N (t q.1.1) =
        MulAction.stabilizer G q.1.2 ⊓ rationalConjugate j N (t q.1.1)) ∧
      (∀ q, ϕ q ∈ locus) ∧
      ∀ δ ∈ locus, ∃ q, B.IsConjugate ((M.comap j).map j) δ (ϕ q)

end Langlands.Endoscopy.Weighted
