import Langlands.Endoscopy.LocalDuality.AbelianH1
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Central descent classes and fibres of abelianization -/

namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

universe u v

/-- The subgroup assertion of VII.7.5 and the equal fibres and inverse image
in VII.7.12 under the localization and abelianization hypotheses. -/
def TamagawaFibresStatement : Prop :=
  ∀ (Γ Z I : Type u) [Group Γ] [TopologicalSpace Γ] [CommGroup Z] [Group I]
    [MulDistribMulAction Γ Z] [MulDistribMulAction Γ I]
    (j : Z →* I) (hj : ∀ (σ : Γ) (z : Z), j (σ • z) = σ • j z),
    (∀ z, j z ∈ Subgroup.center I) →
    ∀ (V : Type v) [Finite V] (Δ T J : V → Type u) [∀ i, Group (Δ i)]
      [∀ i, TopologicalSpace (Δ i)] [∀ i, CommGroup (T i)] [∀ i, Group (J i)]
      [∀ i, MulDistribMulAction (Δ i) (T i)] [∀ i, MulDistribMulAction (Δ i) (J i)]
      (k : ∀ i, T i →* J i) (hk : ∀ i (σ : Δ i) (t : T i), k i (σ • t) = σ • k i t),
    (∀ i t, k i t ∈ Subgroup.center (J i)) →
    let H := LocallyConstantH1 Γ I
    let X := ∀ i, LocallyConstantH1 (Δ i) (J i)
    let c := mapContinuousH1 j hj
    let d := fun i => mapContinuousH1 (k i) (hk i)
    let x₀ : X := fun i => d i 1
    ∀ (res : ∀ i, LocallyConstantH1 Γ Z →* LocallyConstantH1 (Δ i) (T i))
      (loc : H → X) (A G S D Y R : Type u) [CommGroup A] [CommGroup G]
      [CommGroup S] [CommGroup D] (a : H → A) (m : A →* G) (l : A →* S) (r : A →* D)
      (K : Subgroup D) (p : X → S) (out : H → Y) (y₀ : Y) (q : Y → D)
      (b : H → R) (b₀ : R),
    (∀ z i, loc (c z) i = d i (res i z)) →
    (∀ z t, a (c (z * t)) = a (c z) * a (c t)) →
    p x₀ = 1 → (∀ h, l (a h) = p (loc h)) →
    (∀ t x, l t = p x → ∃ h, a h = t ∧ loc h = x) →
    Function.Bijective q → q y₀ = 1 → (∀ h, r (a h) = q (out h)) →
    (∀ h, loc h = x₀ → r (a h) ∈ K → (b h = b₀ ↔ m (a h) = 1)) →
    let U := {h : H | m (a h) = 1 ∧ loc h = x₀ ∧ r (a h) ∈ K}
    let Uab := m.ker ⊓ l.ker ⊓ K.comap r
    let B := {h : H | b h = b₀ ∧ loc h = x₀ ∧ out h = y₀}
    U ⊆ Set.range c →
    (∃ N : Subgroup (LocallyConstantH1 Γ Z),
      (∀ z, z ∈ N ↔ (c z).val = neutral Γ I) ∧
      ∃ e : (LocallyConstantH1 Γ Z ⧸ N) ↪ H,
        (∀ z : LocallyConstantH1 Γ Z, e ↑z = c z) ∧
        ∃ L : Subgroup (LocallyConstantH1 Γ Z ⧸ N), e '' (L : Set _) = U) ∧
    ∃ π : U → Uab, (∀ h, (π h).val = a h.val) ∧ Function.Surjective π ∧
      (∀ t : Uab, Nonempty ({h : U // π h = t} ≃ {h : U // π h = 1})) ∧
      B = {h | h ∈ U ∧ l (a h) = 1 ∧ r (a h) = 1} ∧
      Nat.card U * Nat.card {t : Uab // l t.val = 1 ∧ r t.val = 1} = Nat.card Uab * Nat.card B

end Langlands.Stabilization.Descent
