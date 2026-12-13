import Langlands.Representation.RealReductive.ChamberExpansionSplitDerivative
import Langlands.Representation.RealReductive.CoefficientLeadingExponents

/-! # Linear relations between shifted chamber expansions -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

open NilradicalVanishing

universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ : ParabolicPair R} {X : Type x}

/-- A linear relation with root shifts between the sums holds coefficient by coefficient. -/
theorem polynomial_eq_of_shifted_sum (hR : R.IsInnerType) (hmin : P₀.IsMinimal)
    {ι : Type*} [Fintype ι] (E : CoefficientExpansion P₀ X) (Ei : ι → CoefficientExpansion P₀ X)
    (a : X) (c : ι → ℂ) (γ : ι → Module.Dual ℝ P₀.splitPart)
    (hγ : ∀ i, γ i ∈ AddSubmonoid.closure P₀.positiveRoots)
    (hEfin : E.HasFiniteLeadingExponents) (hEifin : ∀ i, (Ei i).HasFiniteLeadingExponents)
    (f : P₀.splitPart → ℂ) (g : ι → P₀.splitPart → ℂ)
    (hEch : ∀ H ∈ P₀.openPositiveChamber, HasSum (fun ν => E.term ν a H) (f H))
    (hEich : ∀ i, ∀ H ∈ P₀.openPositiveChamber, HasSum (fun ν => (Ei i).term ν a H) (g i H))
    (hsum : ∀ H ∈ P₀.openPositiveChamber,
      f H = ∑ i, c i * ((Real.exp (-γ i H) : ℂ) * g i H)) (ν : P₀.ComplexDual) :
    E.polynomial ν a = ∑ i, c i • (Ei i).polynomial
      (ν + ParabolicPair.ComplexDual.ofReal (P := P₀) (γ i)) a := by
  let D := combination E Ei c γ a
  let S : Set P₀.ComplexDual := E.leadingExponents ∪ ⋃ i, (Ei i).leadingExponents
  have hSfin : S.Finite := hEfin.1.union (Set.finite_iUnion fun i => (hEifin i).1)
  have hexpS : ∀ ν, D.polynomial ν () ≠ 0 →
      ∃ μ ∈ S, ∃ η' ∈ AddSubmonoid.closure P₀.positiveRoots,
        ν = μ - ParabolicPair.ComplexDual.ofReal (P := P₀) η' := by
    intro ν hν
    by_cases h0 : E.polynomial ν a = 0
    · obtain ⟨i, hi⟩ : ∃ i, (Ei i).polynomial
          (ν + ParabolicPair.ComplexDual.ofReal (P := P₀) (γ i)) a ≠ 0 := by
        by_contra! hall
        apply hν
        rw [combination_polynomial, h0]
        simp only [hall, smul_zero, Finset.sum_const_zero, sub_zero]
      obtain ⟨μ, hμ, η', hη', he⟩ :=
        (hEifin i).2 _ (mem_exponents_of_polynomial_ne_zero _ hi)
      refine ⟨μ, Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, hμ⟩), η' + γ i,
        add_mem hη' (hγ i), ?_⟩
      rw [ofReal_add, ← sub_sub, ← he, add_sub_cancel_right]
    · obtain ⟨μ, hμ, η', hη', he⟩ := hEfin.2 ν (mem_exponents_of_polynomial_ne_zero _ h0)
      exact ⟨μ, Set.mem_union_left _ hμ, η', hη', he⟩
  have hsumD : ∀ H ∈ P₀.openPositiveChamber,
      Summable (fun ν => ‖D.term ν () H‖) ∧ HasSum (fun ν => D.term ν () H) 0 := by
    intro H hH
    have hEi (i : ι) : HasSum (fun ξ => (Ei i).term
        (ξ + ParabolicPair.ComplexDual.ofReal (P := P₀) (γ i)) a H) (g i H) := by
      exact (Equiv.addRight (ParabolicPair.ComplexDual.ofReal (P := P₀) (γ i))).hasSum_iff
        (f := fun ξ => (Ei i).term ξ a H) |>.mpr (hEich i H hH)
    have hs := (hEch H hH).sub (hasSum_sum (s := Finset.univ) fun i _ =>
      ((hEi i).mul_left ((Real.exp (-γ i H) : ℂ))).mul_left (c i))
    rw [← hsum H hH, sub_self] at hs
    have hzero : HasSum (fun ξ => D.term ξ () H) 0 := by
      convert hs using 1
      funext ξ
      exact combination_term E Ei c γ a ξ H
    exact ⟨hzero.summable.norm, hzero⟩
  exact sub_eq_zero.mp (chamberExpansionVanishing 𝔸 G R hR P₀ hmin Unit D () S hSfin
    hexpS hsumD ν)

/-- Full chamber expansions agree at any two fixed arguments where their sums agree. -/
theorem polynomial_eq_of_same_sum (hR : R.IsInnerType) (hmin : P₀.IsMinimal)
    (E F : CoefficientExpansion P₀ X) (a b : X)
    (hE : E.HasFiniteLeadingExponents) (hF : F.HasFiniteLeadingExponents)
    (f : P₀.splitPart → ℂ)
    (he : ∀ H ∈ P₀.openPositiveChamber, HasSum (fun ν => E.term ν a H) (f H))
    (hf : ∀ H ∈ P₀.openPositiveChamber, HasSum (fun ν => F.term ν b H) (f H))
    (ν : P₀.ComplexDual) : E.polynomial ν a = F.polynomial ν b := by
  let B : CoefficientExpansion P₀ X := ⟨fun ξ _ => F.polynomial ξ b, F.degreeBound,
    fun ξ _ => F.totalDegree_le ξ b⟩
  have hB : B.HasFiniteLeadingExponents := by
    apply hasFiniteLeadingExponents_of_rootShifts P₀ B F.leadingExponents hF.1
    rintro ξ ⟨_, H, hH⟩
    exact hF.2 ξ ⟨b, H, hH⟩
  have h := polynomial_eq_of_shifted_sum hR hmin E (fun _ : Unit => B) a (fun _ => 1)
    (fun _ => 0) (fun _ => zero_mem _) hE (fun _ => hB) f (fun _ => f) he
    (fun _ => hf) (fun H _ => by simp) ν
  have hzero : ParabolicPair.ComplexDual.ofReal P₀ 0 = 0 :=
    DFunLike.ext _ _ fun H => by rw [ofReal_apply, LinearMap.zero_apply, Complex.ofReal_zero]; rfl
  simpa [B, hzero] using h

/-- Differentiation introduces no new exponents. -/
theorem hasFiniteLeadingExponents_splitDerivative (E : CoefficientExpansion P₀ X)
    (hE : E.HasFiniteLeadingExponents) (Y : P₀.splitPart) :
    (E.splitDerivative Y).HasFiniteLeadingExponents := by
  apply hasFiniteLeadingExponents_of_rootShifts P₀ _ E.leadingExponents hE.1
  rintro ξ ⟨a, H, hH⟩
  apply hE.2
  apply mem_exponents_of_polynomial_ne_zero (a := a)
  intro hz
  exact hH (by simp [coefficient, splitDerivative, directional, hz])

end Langlands.RealReductive.CoefficientExpansion
