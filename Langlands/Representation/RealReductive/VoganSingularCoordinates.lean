import Langlands.Representation.RealReductive.VoganFineMultiplicity
import Langlands.Representation.RealReductive.MinimalParabolicSimpleCoordinates

/-! # Prescribing integral coordinates on the singular roots -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace ParabolicPair
variable (P : ParabolicPair R)

/-- A split vector on which every restricted root is integral. -/
structure IntegralDirection where
  point : P.splitPart
  integral : ∀ {α : Module.Dual ℝ P.splitPart}, P.IsRoot α → ∃ n : ℤ, α point = (n : ℝ)

theorem exists_integralDirection (hp : P.IsMinimal) (d : P.simpleRestrictedRoots → ℤ) :
    ∃ H : P.IntegralDirection, ∀ a : P.simpleRestrictedRoots, a.val H.point = (d a : ℝ) := by
  obtain ⟨H,hH⟩ := P.simpleRootEvaluation_surjective hp (fun a => (d a : ℝ))
  have ev (a : P.simpleRestrictedRoots) : a.val H = (d a : ℝ) := congrFun hH a
  have pos {α : Module.Dual ℝ P.splitPart} (ha : α ∈ P.positiveRoots) : ∃ n : ℤ, α H = (n : ℝ) := by
    obtain ⟨m,hm⟩ := P.exists_sum_simpleRestrictedRoots ha
    refine ⟨∑ a, (m a : ℤ) * d a,?_⟩
    rw [hm]
    simp only [LinearMap.sum_apply,← Nat.cast_smul_eq_nsmul ℝ,LinearMap.smul_apply,
      smul_eq_mul,ev,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  refine ⟨⟨H,fun {α} ha => ?_⟩,ev⟩
  rcases lt_or_gt_of_ne (P.isRoot_apply_regularElement_ne_zero ha) with hn|hp
  · obtain ⟨n,he⟩ := pos (α := -α) ⟨P.isRoot_neg ha,by simpa using hn⟩
    exact ⟨-n,by rw [Int.cast_neg,← he,LinearMap.neg_apply,neg_neg]⟩
  · exact pos ⟨ha,hp⟩

end ParabolicPair

namespace VoganCharacterData.IsFineCompactLabel
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,w} Q.levi.group} (h : γ.IsFineCompactLabel Q P δ ν μ)
local notation "S" => P.lexChamber (P.evenVector δ)
include h

theorem singular_simple {α : Module.Dual ℝ P.splitPart} (ha : α ∈ P.positiveSingularRoots δ) :
    α ∈ (S).simpleRestrictedRoots := by
  refine ⟨⟨ha.1.1,(P.lexChamber_positive _ ha.1.1).mpr (.inr ⟨ha.2,ha.1.2⟩)⟩,?_⟩
  intro β hb η he e
  change Module.Dual ℝ P.splitPart at β η
  change α = β + η at e
  have hb' := (P.lexChamber_positive (P.evenVector δ) (α := β) hb.1).mp hb.2
  have he' := (P.lexChamber_positive (P.evenVector δ) (α := η) he.1).mp he.2
  have hz := ha.2
  rw [e,LinearMap.add_apply] at hz
  have h1 : β (P.evenVector δ) = 0 := by
    rcases hb' with h|h
    · rcases he' with h'|h' <;> linarith
    · exact h.1
  have h2 : η (P.evenVector δ) = 0 := by linarith
  by_cases hn : β = η
  · apply (h.singular_reduced ha.1.1 ha.2).2
    rw [e,hn,← two_smul ℝ,smul_smul,show (1/2 : ℝ) * 2 = 1 by norm_num,one_smul]
    exact he.1
  · have ho : β ≠ -η := fun h' => ha.1.1.1 (by rw [e,h',neg_add_cancel])
    apply ha.1.1.2
    rw [e]
    exact h.singular_sum_eq_bot hb.1 he.1 h1 h2 hn ho

/-- The singular coordinates can be prescribed independently as integers. -/
theorem exists_singular_direction (d : P.positiveSingularRoots δ → ℤ) :
    ∃ H : P.IntegralDirection, ∀ a : P.positiveSingularRoots δ, a.val H.point = (d a : ℝ) := by
  classical
  let f (i : (S).simpleRestrictedRoots) :=
    if hi : i.val ∈ P.positiveSingularRoots δ then d ⟨i.val,hi⟩ else 0
  obtain ⟨H,hH⟩ := (S).exists_integralDirection h.1.1.isMinimal f
  refine ⟨⟨H.point,fun {_} ha => H.integral ha⟩,fun a => ?_⟩
  have he := hH ⟨a.val,h.singular_simple a.property⟩
  change a.val H.point = ((if hi : a.val ∈ P.positiveSingularRoots δ then
    d ⟨a.val,hi⟩ else 0 : ℤ) : ℝ) at he
  simpa only [a.property,↓reduceDIte] using he

end VoganCharacterData.IsFineCompactLabel
end Langlands.RealReductive
