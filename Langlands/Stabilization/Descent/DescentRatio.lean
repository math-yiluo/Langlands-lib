import Langlands.Stabilization.Descent.DescentRoots
import Langlands.Stabilization.Descent.DescentParameters

/-! # The ratio and sum of the transfer constants in MW VII.6.9 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open DescentParameters Filter _root_.Topology

universe u

namespace DescentRatio

variable {X Q : Type u} [CommGroup Q] [TopologicalSpace Q]

/-- The two contributions to the argument of the pairing in (6), after
passing to classes and discarding rational factors. -/
structure Imp (l : Filter X) (c : Q →ₜ* ℂˣ) where
  H : Type u
  [hGroup : CommGroup H]
  lift : Q →* H
  test : H →* ℂˣ
  compatible : ∀ t, test (lift t) = c t
  U : Type u
  [uGroup : CommGroup U]
  [uTopology : TopologicalSpace U]
  change : U →* H
  character : U →ₜ* ℂˣ
  evaluates : ∀ y, test (change y) = character y
  perturb : X → U
  small : Tendsto perturb l (𝓝 1)

attribute [instance] Imp.hGroup Imp.uGroup Imp.uTopology

/-- The factor `Δ_imp` is the inverse of the pairing. -/
def Imp.value {l : Filter X} {c : Q →ₜ* ℂˣ} (d : Imp l c) (q : Q) (x : X) : ℂˣ :=
  (d.test (d.change (d.perturb x) * d.lift q))⁻¹

/-- Input for a pair of indices, with the outside quotient (2) in its
inverse orientation. The same perturbation parameter controls both indices. -/
structure Comparison (q : Q) (c c' : Q →ₜ* ℂˣ) (δ δ' : ℂˣ) where
  B : Type u
  l : Filter B
  nontrivial : l.NeBot
  I : Type u
  [orbits : Fintype I]
  roots : I → ComparisonRoot l
  d : Imp l c
  d' : Imp l c'
  V : Type u
  outside : Finset V
  normalized : V → B → ℂˣ
  normalized' : V → B → ℂˣ
  match_outside : ∀ v ∈ outside, ∀ᶠ x in l, normalized v x = normalized' v x
  localRatio : B → ℂˣ
  limit : Tendsto localRatio l (𝓝 (δ' / δ))
  factors : ∀ᶠ x in l, localRatio x =
    ((∏ i, (roots i).factor (roots i).s' x) / ∏ i, (roots i).factor (roots i).s x) *
    (d'.value q x / d.value q x) * ∏ v ∈ outside, normalized v x / normalized' v x

attribute [instance] Comparison.orbits

end DescentRatio

/-- Translation in the parameter fibre computes the quotient of constants,
and the sum detects the annihilator when the fibre is nonempty. -/
def DescentRatioStatement : Prop :=
  DescentRootsStatement.{u} →
  ∀ {P S A W Q J : Type u} [CommGroup P] [CommGroup S] [CommGroup A]
    [CommGroup Q] [TopologicalSpace Q] [Fintype J]
    (p₁ : P →* S) (p₂ : P →* A) {X : W → Type u} [∀ w, CommGroup (X w)]
    (r : ∀ w, P →* X w) (Z : ∀ w, Subgroup (X w)) (s : S) (a : A)
    (e : J ≃ ↥(fibre p₁ p₂ r Z s a)) [Fintype (homogeneous p₁ p₂ r Z)]
    (dual : P →* (Q →ₜ* ℂˣ)) (Q₀ : Subgroup Q) (q : Q) (δ : J → ℂˣ),
    (∀ t, t ∈ Q₀ ↔ ∀ p ∈ homogeneous p₁ p₂ r Z, dual p t = 1) →
    (∀ j k, Nonempty (DescentRatio.Comparison q (dual (e j).val) (dual (e k).val) (δ j) (δ k))) →
    let P₀ := homogeneous p₁ p₂ r Z
    let Δ := ∑ j, (δ j : ℂ)
    (∀ j, (∃ E : P₀ ≃ J, ∀ p, (e (E p)).val = p.val * (e j).val ∧
      δ (E p) / δ j = (dual p.val q)⁻¹) ∧
      Δ = (δ j : ℂ) * ∑ p : P₀, (↑((dual p.val q)⁻¹) : ℂ) ∧
      (q ∈ Q₀ → Δ = (δ j : ℂ) * Nat.card P₀)) ∧
    (Δ ≠ 0 ↔ Nonempty J ∧ q ∈ Q₀)

end Langlands.Stabilization.Descent
