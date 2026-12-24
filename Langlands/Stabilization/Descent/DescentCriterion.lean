import Langlands.Stabilization.Descent.DescentSelection

/-! # Membership of the constructed element in the selected descent set -/

namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy DescentInclusion

universe u v

namespace DescentInclusion.Localization

variable {Γ Δ I J G H : Type u} [Group Γ] [Group Δ] [TopologicalSpace Γ]
  [TopologicalSpace Δ] [Group I] [Group J] [Group G] [Group H]
  [MulDistribMulAction Γ I] [MulDistribMulAction Δ J]
  [MulDistribMulAction Γ G] [MulDistribMulAction Δ H]
  {D : DescentInclusion Γ I G} {E : DescentInclusion Δ J H}

/-- The projected local factors of VII.7.7(8) and (11). The elements
`x`, `k`, `g`, `h` denote the images under the simply connected covering. -/
structure Factors (r : D.Localization E) (z : G) (K : Set E.Y) where
  θ : H ≃* H
  T : Subgroup H
  abelian : ∀ u ∈ T, ∀ w ∈ T, Commute u w
  fixed : ∀ u ∈ T, θ u = u → u ∈ E.j.range
  m : J
  x : H
  k : H
  g : H
  h : H
  a : H
  b : H
  compact : E.Y
  allowed : compact ∈ K
  decomp : compact.val = b * k
  rat : a * g ∈ fixedGroup Δ H
  ratH : h ∈ fixedGroup Δ H
  comm : Commute a k
  center : r.g z ∈ Subgroup.center H
  torus : r.g z ∈ T ∧ b ∈ T ∧ a ∈ T ∧ x ∈ T
  relation : b*a*x⁻¹ * (θ (b*a*x⁻¹))⁻¹ = r.g z * (θ (r.g z))⁻¹

end DescentInclusion.Localization

/-- The global test (5) and the local factorizations (8), (11) imply
(12)–(14) and give integral representatives under the indicated conditions. -/
def DescentCriterionStatement : Prop :=
  ∀ (Γ I G S : Type u) [Group Γ] [TopologicalSpace Γ] [Group I] [Group G] [Group S]
    [MulDistribMulAction Γ I] [MulDistribMulAction Γ G] [MulDistribMulAction Γ S]
    (D : DescentInclusion Γ I G) (π : S →* G) (θ : G ≃* G) (z : G)
    (Ysc : S) (α δ : Γ → S),
    (∀ (σ : Γ) t, π (σ • t) = σ • π t) → z ∈ Subgroup.center G →
    (∀ i, θ (D.j i) = D.j i) →
    (∀ t ∈ Subgroup.center G, θ t = t → t ∈ (Subgroup.center I).map D.j) →
    (∀ σ, boundary Γ Ysc σ = α σ * δ σ) → (∀ σ, π (α σ) ∈ D.j.range) →
    (∀ σ, ∃ d ∈ Subgroup.center I, ∃ c ∈ Subgroup.center G, π (δ σ) = D.j d * c) →
    (∀ σ, π (δ σ) * (θ (π (δ σ)))⁻¹ =
      (σ • z * z⁻¹) * (θ (σ • z * z⁻¹))⁻¹) →
    ∃ Y : D.Y, Y.val = z * π Ysc ∧
      (∀ σ, ∃ d ∈ Subgroup.center I, boundary Γ Y.val σ = π (α σ) * D.j d) ∧
      ∀ (W : Type v) (Δ J H : W → Type u) [∀ v, Group (Δ v)] [∀ v, TopologicalSpace (Δ v)]
        [∀ v, Group (J v)] [∀ v, Group (H v)] [∀ v, MulDistribMulAction (Δ v) (J v)]
        [∀ v, MulDistribMulAction (Δ v) (H v)] (E : ∀ v, DescentInclusion (Δ v) (J v) (H v))
        (r : ∀ v, D.Localization (E v)) (K : ∀ v, Set (E v).Y)
        (F : ∀ v, (r v).Factors z (K v)),
      (∀ v, (r v).g (π Ysc) = (E v).j (F v).m * (F v).x * (F v).k * (F v).g * (F v).h) →
      (∀ v, (r v).meets (K v) Y) ∧
      ∀ (v : W) (j : I) (g' : fixedGroup Γ G),
        let f := F v
        ∃ ξ : J v, (E v).j ξ ∈ f.T ∧ f.θ ((E v).j ξ) = (E v).j ξ ∧
          (r v).g z = (E v).j ξ * f.x⁻¹ * f.b * f.a ∧
          let i := (r v).i j * f.m * ξ
          let t := f.a * f.g * f.h * (r v).g g'.val
          t ∈ fixedGroup (Δ v) (H v) ∧
          (r v).g (D.j j * Y.val * g'.val) = (E v).j i * f.compact.val * t ∧
          (∀ σ, (r v).g (boundary Γ (D.j j * Y.val * g'.val) ((r v).ρ σ)) =
            boundary (Δ v) ((E v).j i * f.compact.val) σ) ∧
          ∀ L : Subgroup (H v), (r v).g (D.j j) ∈ L → (r v).g z ∈ L →
            (E v).j f.m ∈ L → f.x ∈ L → f.b ∈ L → f.a ∈ L → (E v).j i ∈ L

end Langlands.Stabilization.Descent
