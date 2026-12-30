import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWingTempered
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEpsilonFlags

/-! # Exchanging the two split completions of an orthogonal flag -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive SmoothModel
open private subgroupEquiv from
  Langlands.Representation.RealReductive.LanglandsClassification.CompactConjugateLanglandsData

section Outer

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {S : RealReductiveGroup A H} {R : RealReductiveGroup A G}
  (i : OpenRealization S R) (P : ParabolicPair S) (k : R.maximalCompact)
  (τ : H ≃* H) (hτ : ∀ x, i.inc (τ x) = (k : G)⁻¹ * i.inc x * k)

/-- The pullback on the whole Levi for the same representative as `outerLevi`. -/
def SmoothModel.OpenRealization.outerFullLevi :
    (i.outer P k).leviSubgroup ≃ₜ* P.leviSubgroup :=
  subgroupEquiv (i.outerAut k τ hτ) _ _ fun x => by
    change τ x ∈ P.leviSubgroup ↔ _
    rw [← i.mem_levi, ← i.mem_levi (i.outer P k), hτ]
    have h := WeylLift.conj_mem_levi_iff (P := i.ambient P)
      (Q := (i.ambient P).compactConjugate k) (k : G) rfl ((k : G)⁻¹ * i.inc x * k)
    rw [← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right] at h
    exact h.symm

theorem SmoothModel.OpenRealization.outerFullLevi_zero
    (x : (i.outer P k).zeroLeviSubgroup) (hx : x.val ∈ (i.outer P k).leviSubgroup) :
    (i.outerFullLevi P k τ hτ ⟨x.val, hx⟩).val = (i.outerLevi P k τ hτ x).val := rfl

theorem SmoothModel.OpenRealization.outerFullLevi_compact
    (x : (i.outer P k).leviSubgroup) (hx : x ∈ (i.outer P k).leviGroup.maximalCompact) :
    i.outerFullLevi P k τ hτ x ∈ P.leviGroup.maximalCompact := by
  rw [ParabolicPair.leviGroup_maximalCompact, Subgroup.mem_subgroupOf] at hx ⊢
  exact i.outer_compact k τ hτ x.val hx

end Outer

namespace ClassicalForm

open Langlands.Shimura SplitBC ArchimedeanGLFactor MeasureTheory
open Langlands.Weil.Archimedean Langlands.Endoscopy.Parameter ComplexClassical
open scoped _root_.Matrix

universe w

section Charts

variable {m : ℕ} (c : EvenOrthogonal.Cuts m) {K : Type} [RCLike K]
  [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)

local notation "E" => compactEpsilon m true K hp
local notation "S" => specialWingPair c hp
local notation "O" => fullWingPair c hp
local notation "L" => cutLabel SplitBC.Family.sp c.finish

abbrev otherSpecialPair := epsilonPair m true K hp S
abbrev otherFullPair := (O).compactConjugate E

theorem otherSpecialPair_eq : otherSpecialPair c hp =
    (specialFlag m true K hp (L ∘ epsilonPerm m true)
      (epsilonPerm_dual m true L (cutLabel_isSelfDual c.finish))).pair :=
  epsilon_specialFlag m true K hp L (cutLabel_isSelfDual c.finish)

theorem otherFullPair_eq : otherFullPair c hp =
    (orthogonalFlag m true K hp (L ∘ epsilonPerm m true)
      (epsilonPerm_dual m true L (cutLabel_isSelfDual c.finish))).pair := by
  rw [← ambient_specialFlag, ← otherSpecialPair_eq]
  unfold otherFullPair fullWingPair
  rw [← Grading.ofPair_pair ((orthogonalFlag m true K hp L
    (cutLabel_isSelfDual c.finish)).pair.compactConjugate E),
    ← Grading.ofPair_pair ((evenInclusion m true K hp).ambient _)]
  rfl

/-- Pullback from the second special orthogonal Levi to the first. -/
def specialExchange : (otherSpecialPair c hp).leviSubgroup ≃ₜ* (S).leviSubgroup :=
  (evenInclusion m true K hp).outerFullLevi S E (epsilonTwist m true K)
    (epsilon_pullback m true K hp)

/-- Pullback for the corresponding completed flags in the full group. -/
def fullExchange : (otherFullPair c hp).leviSubgroup ≃ₜ* (O).leviSubgroup :=
  WeylLift.fullLevi (P := O) (Q := otherFullPair c hp) (epsilon m true K) rfl

def otherSpecialEquiv := (specialWingEquiv c hp).trans (specialExchange c hp).symm
def otherFullEquiv := (fullWingEquiv c hp).trans (fullExchange c hp).symm

theorem otherSpecialEquiv_apply (a : c.finish.Blocks K) :
    (otherSpecialEquiv c hp a).val.val =
      reflection m true K * wingMatrix c a * (reflection m true K)⁻¹ := rfl

theorem otherFullEquiv_apply (a : c.finish.Blocks K) :
    (otherFullEquiv c hp a).val.val =
      reflection m true K * wingMatrix c a * (reflection m true K)⁻¹ := rfl

theorem otherSpecial_compact (g : (otherSpecialPair c hp).leviSubgroup)
    (hg : g ∈ (otherSpecialPair c hp).leviGroup.maximalCompact) (i : c.finish.ends) :
    star ((otherSpecialEquiv c hp).symm g i).val * ((otherSpecialEquiv c hp).symm g i).val = 1 :=
  specialWing_compact c hp (specialExchange c hp g)
    ((evenInclusion m true K hp).outerFullLevi_compact S E (epsilonTwist m true K)
      (epsilon_pullback m true K hp) g hg) i

theorem otherFull_compact (g : (otherFullPair c hp).leviSubgroup)
    (hg : g ∈ (otherFullPair c hp).leviGroup.maximalCompact) (i : c.finish.ends) :
    star ((otherFullEquiv c hp).symm g i).val * ((otherFullEquiv c hp).symm g i).val = 1 := by
  apply fullWing_compact c hp (fullExchange c hp g) _ i
  rw [ParabolicPair.leviGroup_maximalCompact, Subgroup.mem_subgroupOf] at hg ⊢
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (E).property) hg) (E).property

end Charts

section Change

variable {ι : Type} [Fintype ι] {M N : Type} [Group M] [Group N]
  [TopologicalSpace M] [TopologicalSpace N] {n : ι → ℕ}

theorem realProductParameter_transport (e : (∀ i, GL (Fin (n i)) ℝ) ≃ₜ* M) (f : M ≃ₜ* N)
    (π : HilbertRepresentation.{0,w} N) (φ : ∀ i, LRep .archimedean RealWeil (n i)) :
    IsRealProductParameter (e.trans f) π φ ↔
      IsRealProductParameter e (π.restrictHom f.toMonoidHom f.continuous) φ := Iff.rfl

theorem complexProductParameter_transport (e : (∀ i, GL (Fin (n i)) ℂ) ≃ₜ* M) (f : M ≃ₜ* N)
    (π : HilbertRepresentation.{0,w} N) (χ : ∀ i, TorusCharacter (n i)) :
    IsComplexProductParameter (e.trans f) π χ ↔
      IsComplexProductParameter e (π.restrictHom f.toMonoidHom f.continuous) χ := Iff.rfl

end Change

variable {m : ℕ} (c : EvenOrthogonal.Cuts m)

section Real

local notation "hp" => isPositive_ofStar_realMatrix (size SplitBC.Family.sp (m+1))
local notation "P" => otherSpecialPair c hp
local notation "Q" => otherFullPair c hp

theorem otherSpecial_exists_realProductParameter (hGL : TemperedGLParameterStatement.{w})
    (π : HilbertRepresentation.{0,w} (P).leviSubgroup) (hu : π.IsUnitary) (hi : π.IsIrreducible)
    [MeasurableSpace (P).leviGroup.zeroGroup] [BorelSpace (P).leviGroup.zeroGroup]
    (μ : Measure (P).leviGroup.zeroGroup) [μ.IsHaarMeasure] (ht : IsTempered (P).leviGroup π μ) :
    ∃ φ, IsRealProductParameter (otherSpecialEquiv c hp) π φ := by
  refine exists_realProductParameter (P).leviGroup hGL (otherSpecialEquiv c hp) ?_ π hu hi μ ht
  intro g hg i
  apply ((generalLinearStructure (c.finish.width i)).1.1 _).2
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact otherSpecial_compact c hp g hg i

theorem otherFull_exists_realProductParameter (hGL : TemperedGLParameterStatement.{w})
    (π : HilbertRepresentation.{0,w} (Q).leviSubgroup) (hu : π.IsUnitary) (hi : π.IsIrreducible)
    [MeasurableSpace (Q).leviGroup.zeroGroup] [BorelSpace (Q).leviGroup.zeroGroup]
    (μ : Measure (Q).leviGroup.zeroGroup) [μ.IsHaarMeasure] (ht : IsTempered (Q).leviGroup π μ) :
    ∃ φ, IsRealProductParameter (otherFullEquiv c hp) π φ := by
  refine exists_realProductParameter (Q).leviGroup hGL (otherFullEquiv c hp) ?_ π hu hi μ ht
  intro g hg i
  apply ((generalLinearStructure (c.finish.width i)).1.1 _).2
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact otherFull_compact c hp g hg i

end Real

section Complex

local notation "hp" => isPositive_ofStar_complexMatrix (size SplitBC.Family.sp (m+1))
local notation "P" => otherSpecialPair c hp
local notation "Q" => otherFullPair c hp

theorem otherSpecial_exists_complexProductParameter (hGL : TemperedGLParameterStatement.{w})
    (π : HilbertRepresentation.{0,w} (P).leviSubgroup) (hu : π.IsUnitary) (hi : π.IsIrreducible)
    [MeasurableSpace (P).leviGroup.zeroGroup] [BorelSpace (P).leviGroup.zeroGroup]
    (μ : Measure (P).leviGroup.zeroGroup) [μ.IsHaarMeasure] (ht : IsTempered (P).leviGroup π μ) :
    ∃ χ, IsComplexProductParameter (otherSpecialEquiv c hp) π χ := by
  refine exists_complexProductParameter (P).leviGroup hGL (otherSpecialEquiv c hp) ?_ π hu hi μ ht
  exact fun g hg i => ((generalLinearStructure (c.finish.width i)).2.1.1 _).2
    (otherSpecial_compact c hp g hg i)

theorem otherFull_exists_complexProductParameter (hGL : TemperedGLParameterStatement.{w})
    (π : HilbertRepresentation.{0,w} (Q).leviSubgroup) (hu : π.IsUnitary) (hi : π.IsIrreducible)
    [MeasurableSpace (Q).leviGroup.zeroGroup] [BorelSpace (Q).leviGroup.zeroGroup]
    (μ : Measure (Q).leviGroup.zeroGroup) [μ.IsHaarMeasure] (ht : IsTempered (Q).leviGroup π μ) :
    ∃ χ, IsComplexProductParameter (otherFullEquiv c hp) π χ := by
  refine exists_complexProductParameter (Q).leviGroup hGL (otherFullEquiv c hp) ?_ π hu hi μ ht
  exact fun g hg i => ((generalLinearStructure (c.finish.width i)).2.1.1 _).2
    (otherFull_compact c hp g hg i)

end Complex

end ClassicalForm
end Langlands.Endoscopy.GenericIntertwining
