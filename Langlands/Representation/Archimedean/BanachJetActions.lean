import Langlands.Analysis.CoefficientJetMaps
import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.Geometry.Manifold.LinearLieGroup.Units
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! # Finite jets of Banach actions in coefficient coordinates -/

noncomputable section

open Langlands.Analysis.CoefficientJetMaps
open scoped ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.BanachJetActions

universe uG uE uA

section CoefficientAction

variable {G : Type uG} [Group G]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (ρ : G → ℕ → E →L[ℂ] E)

/-- The Taylor coefficient identities for the identity element and multiplication. -/
structure IsCoefficientAction : Prop where
  one : ∀ d x, ρ 1 d x = if d = 0 then x else 0
  mul : ∀ g h d x, (∑ a ∈ Finset.range (d + 1), ρ g (d - a) (ρ h a x)) = ρ (g * h) d x

/-- The coefficient of degree zero defines a bounded action on the base carrier. -/
def constantRepresentation (hρ : IsCoefficientAction ρ) : G →* (E →L[ℂ] E) where
  toFun g := ρ g 0
  map_one' := ContinuousLinearMap.ext fun x => by
    simpa using hρ.one 0 x
  map_mul' g h := ContinuousLinearMap.ext fun x => by
    simpa only [zero_add, Finset.sum_range_one, Nat.sub_zero, mul_apply_eq_comp]
      using (hρ.mul g h 0 x).symm

/-- Truncated Cauchy multiplication defines an action on finite Banach jets. -/
def jetRepresentation (m : ℕ) (hρ : IsCoefficientAction ρ) :
    G →* ((Fin m → E) →L[ℂ] (Fin m → E)) where
  toFun g := jetMap m (ρ g)
  map_one' := by
    classical
    have h₁ : ρ 1 = fun d => if d = 0 then ContinuousLinearMap.id ℂ E else 0 := by
      funext d
      apply ContinuousLinearMap.ext
      intro x
      simp only [hρ.one]
      split_ifs <;> rfl
    apply ContinuousLinearMap.ext
    intro x
    funext i
    change jetMap m (ρ 1) x i = x i
    rw [h₁, jetMap_monomial_apply]
    simp
  map_mul' g h := by
    change jetMap m (ρ (g * h)) = (jetMap m (ρ g)).comp (jetMap m (ρ h))
    exact (coefficientJetComposition _ _ _ (ρ h) (ρ g) (ρ (g * h)) (hρ.mul g h) m).symm

theorem jetRepresentation_apply {m : ℕ} (hρ : IsCoefficientAction ρ)
    (g : G) (x : Fin m → E) (i : Fin m) :
    jetRepresentation ρ m hρ g x i =
      ∑ j : Fin m, if j.val ≤ i.val then ρ g (i.val - j.val) (x j) else 0 :=
  jetMap_apply (ρ g) x i

theorem isContinuousRepresentation_jet [TopologicalSpace G]
    (m : ℕ) (hρ : IsCoefficientAction ρ)
    (hc : ∀ d : ℕ, Continuous (fun p : G × E => ρ p.1 d p.2)) :
    IsContinuousRepresentation (jetRepresentation ρ m hρ) := by
  change Continuous (fun p : G × (Fin m → E) => jetRepresentation ρ m hρ p.1 p.2)
  apply continuous_pi
  intro i
  simp_rw [jetRepresentation_apply]
  apply continuous_finsetSum
  intro j _
  by_cases hj : j.val ≤ i.val
  · simp only [hj, ↓reduceIte]
    exact (hc _).comp (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))
  · simp only [hj, ↓reduceIte]
    exact continuous_const

end CoefficientAction

section SmoothJets

variable {A : Type uA} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (ρ : Aˣ → ℕ → E →L[ℂ] E) (hρ : IsCoefficientAction ρ)

local notation "I" => 𝓘(ℝ, A)
local notation "R₀" => constantRepresentation ρ hρ

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem jetRepresentation_apply_add {m : ℕ} (g : Aˣ) (x : Fin m → E) (i : Fin m) :
    jetRepresentation ρ m hρ g x i =
      (∑ j ∈ Finset.univ.erase i, if j.val ≤ i.val then ρ g (i.val - j.val) (x j) else 0) +
      ρ g 0 (x i) := by
  rw [jetRepresentation_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp

/-- If each coefficient orbit of a smooth base vector is smooth, the smooth
vectors of a finite Banach jet are exactly tuples of smooth base vectors. -/
theorem isSmoothVector_jet_iff
    (h : ∀ d x, IsSmoothVector I R₀ x → ContMDiff I 𝓘(ℝ, E) ∞ (fun g => ρ g d x))
    {m : ℕ} (x : Fin m → E) :
    IsSmoothVector I (jetRepresentation ρ m hρ) x ↔ ∀ i, IsSmoothVector I R₀ (x i) := by
  change ContMDiff I 𝓘(ℝ, Fin m → E) ∞
    (fun g => jetRepresentation ρ m hρ g x) ↔ _
  rw [contMDiff_pi_module_iff]
  constructor
  · intro hs
    have hall (a : ℕ) : ∀ i : Fin m, i.val = a → IsSmoothVector I R₀ (x i) := by
      induction a using Nat.strong_induction_on with
      | h a ih =>
        intro i hi
        have hLower : ContMDiff I 𝓘(ℝ, E) ∞ (fun g =>
            ∑ j ∈ Finset.univ.erase i, if j.val ≤ i.val then ρ g (i.val - j.val) (x j) else 0) := by
          apply contMDiff_finsetSum
          intro j hj
          by_cases hji : j.val ≤ i.val
          · have hne := (Finset.mem_erase.mp hj).1
            have hlt : j.val < a := by
              refine hi ▸ lt_of_le_of_ne hji ?_
              exact fun he => hne (Fin.ext he)
            simpa only [hji, ↓reduceIte] using h (i.val - j.val) (x j) (ih j.val hlt j rfl)
          · simp only [hji, ↓reduceIte]
            exact contMDiff_const
        change ContMDiff I 𝓘(ℝ, E) ∞ (fun g => ρ g 0 (x i))
        simpa only [jetRepresentation_apply_add, add_sub_cancel_left] using (hs i).sub hLower
    exact fun i => hall i.val i rfl
  · intro hs i
    simp_rw [jetRepresentation_apply]
    apply contMDiff_finsetSum
    intro j _
    by_cases hj : j.val ≤ i.val
    · simpa only [hj, ↓reduceIte] using h (i.val - j.val) (x j) (hs j)
    · simp only [hj, ↓reduceIte]
      exact contMDiff_const

/-- Continuous coefficient identities define a continuous Banach jet action.
Its smooth vectors are characterized by their coordinates. -/
def BanachJetActionStatement : Prop :=
  (∀ d : ℕ, Continuous (fun p : Aˣ × E => ρ p.1 d p.2)) →
    (∀ d x, IsSmoothVector I R₀ x → ContMDiff I 𝓘(ℝ, E) ∞ (fun g => ρ g d x)) →
    ∀ m : ℕ, IsContinuousRepresentation (jetRepresentation ρ m hρ) ∧
      ∀ x : Fin m → E,
        IsSmoothVector I (jetRepresentation ρ m hρ) x ↔ ∀ i, IsSmoothVector I R₀ (x i)

theorem banachJetAction : BanachJetActionStatement ρ hρ :=
  fun hc hs m => ⟨isContinuousRepresentation_jet ρ m hρ hc, isSmoothVector_jet_iff ρ hρ hs⟩

end SmoothJets

end Langlands.Archimedean.BanachJetActions
