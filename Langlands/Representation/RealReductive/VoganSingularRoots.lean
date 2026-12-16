import Langlands.Representation.RealReductive.VoganEvenChamber
import Langlands.Representation.RealReductive.VoganRootMultiples
import Langlands.Representation.RealReductive.AdjointCoefficientAlgebra
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsParameterTraceDual

/-! # Singular roots of the even chamber vector -/

noncomputable section
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace ParabolicPair
variable (P : ParabolicPair R) (δ : P.zeroLeviSubgroup →* ℂˣ)

/-- Trace dual of the sum of the positive even roots. -/
def evenVector : P.splitPart := (P.exists_isTraceDual_of_linearForm (P.evenSum δ)).choose

theorem evenVector_spec : P.IsTraceDual (P.evenSum δ) (P.evenVector δ) :=
  (P.exists_isTraceDual_of_linearForm (P.evenSum δ)).choose_spec

theorem evenVector_fixed {k : P.compactWeylNormalizer}
    (hk : P.compactRootAction k (P.evenSum δ) = P.evenSum δ) :
    P.compactSplitAction k (P.evenVector δ) = P.evenVector δ := by
  refine ParabolicPair.IsTraceDual.unique ?_ (P.evenVector_spec δ)
  intro X
  change traceForm (R.ad (k.val : G) (P.evenVector δ)) (X : A) = _
  rw [R.traceForm_ad,← hk,P.compactRootAction_apply]
  exact P.evenVector_spec δ ((P.compactSplitAction k).symm X)

theorem eq_zero_of_splitTrace_nonpos {X : P.splitPart} (h : traceForm (X : A) X ≤ 0) : X = 0 := by
  by_contra hn
  exact h.not_gt (P.traceForm_self_pos_of_mem X.property fun e => hn (Subtype.ext e))

end ParabolicPair

namespace VoganRealRootTriple
variable {P : ParabolicPair R} {α β : Module.Dual ℝ P.splitPart} (D : VoganRealRootTriple P α)

/-- Scale factor relating the coroot to the trace dual of its root. -/
def traceScale : ℝ := traceForm (D.positive : A) (R.dagger D.positive)

theorem trace_coroot (X : P.splitPart) : traceForm (D.coroot : A) X = α X * D.traceScale := by
  rw [← D.bracket]
  change traceForm ((D.positive : A) * -((R.lieCartan D.positive : R.lieAlgebra) : A) -
    -((R.lieCartan D.positive : R.lieAlgebra) : A) * D.positive) X = _
  rw [R.coe_lieCartan,neg_neg,P.traceForm_commutator_dagger D.positive_mem]
  rfl

theorem traceScale_pos : 0 < D.traceScale := by
  have hn : (D.coroot : A) ≠ 0 := by
    intro he
    have hh := D.coroot_value
    rw [show D.coroot = 0 from Subtype.ext he,map_zero] at hh
    norm_num at hh
  have hh := P.traceForm_self_pos_of_mem D.coroot.property hn
  rw [D.trace_coroot,D.coroot_value] at hh
  exact pos_of_mul_pos_right hh (by norm_num)

theorem traceScale_pairing (E : VoganRealRootTriple P β) :
    α E.coroot * D.traceScale = β D.coroot * E.traceScale := by
  rw [← D.trace_coroot,← E.trace_coroot,traceForm_comm]

theorem sign_eq_one_of_double (E : VoganRealRootTriple P ((2 : ℝ) • α)) : D.sign = 1 := by
  have hα : α E.coroot = 1 := by
    have ht := E.coroot_value
    rw [LinearMap.smul_apply,smul_eq_mul] at ht
    linarith
  have he : D.coroot = (2 : ℤ) • E.coroot := by
    rw [← sub_eq_zero,show (2 : ℤ) • E.coroot = (2 : ℝ) • E.coroot by norm_num [two_smul]]
    apply P.eq_zero_of_splitTrace_nonpos
    let X := D.coroot - (2 : ℝ) • E.coroot
    have hx : α X = 0 := by simp [X,D.coroot_value,hα]
    change traceForm ((D.coroot : A) - (2 : ℝ) • (E.coroot : A)) (X : A) ≤ 0
    rw [traceForm_sub_left,traceForm_smul_left,D.trace_coroot,E.trace_coroot,
      LinearMap.smul_apply,hx]
    simp
  rw [D.sign_zsmul E 2 he,show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,zpow_natCast,E.sign_sq]

end VoganRealRootTriple

namespace VoganCharacterData.IsFineCompactLabel
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,w} Q.levi.group} (h : γ.IsFineCompactLabel Q P δ ν μ)
  {α β : Module.Dual ℝ P.splitPart}
include h

theorem evenVector_pos (ha : α ∈ P.positiveEvenRoots δ) : 0 < α (P.evenVector δ) := by
  obtain ⟨D,hd,_⟩ := h.even_reflection ((P.mem_positiveEvenRoots δ).mp ha).1
  have hp := ParabolicPair.evenSum_coroot_pos ha D hd
  rw [← P.evenVector_spec δ D.coroot,traceForm_comm,D.trace_coroot] at hp
  exact pos_of_mul_pos_left hp D.traceScale_pos.le

theorem evenVector_ne_zero (ha : P.IsEvenRoot δ α) : α (P.evenVector δ) ≠ 0 := by
  rcases (P.isRoot_apply_regularElement_ne_zero ha.1.1).lt_or_gt with hn|hp
  · have he := h.evenVector_pos ((P.mem_positiveEvenRoots δ).mpr
      ⟨ha.neg,by rw [LinearMap.neg_apply,neg_pos]; exact hn⟩)
    rw [LinearMap.neg_apply,neg_pos] at he
    exact he.ne
  · exact (h.evenVector_pos ((P.mem_positiveEvenRoots δ).mpr ⟨ha,hp⟩)).ne'

/-- A root vanishing on the even vector cannot have a half root. -/
theorem singular_reduced (ha : P.IsRoot α) (hs : α (P.evenVector δ) = 0) : P.IsReducedRoot α := by
  refine ⟨ha,fun hh => ?_⟩
  have hd : P.IsRoot ((2 : ℝ) • ((1 / 2 : ℝ) • α)) := by
    rw [smul_smul,show (2 : ℝ) * (1/2) = 1 by norm_num,one_smul]
    exact ha
  let D := P.rootTriple h.1.1.isMinimal hh
  let E := P.rootTriple h.1.1.isMinimal hd
  have he : P.IsEvenRoot δ ((1 / 2 : ℝ) • α) :=
    ⟨P.reduced_of_double_root h.1.1.isMinimal hh hd,D,by rw [D.sign_eq_one_of_double E,map_one]⟩
  exact h.evenVector_ne_zero he (by rw [LinearMap.smul_apply,hs,smul_zero])

theorem singular_sign (ha : P.IsRoot α) (hs : α (P.evenVector δ) = 0) (D : VoganRealRootTriple P α) :
    (δ D.sign : ℂ) = -1 := by
  have he : (δ D.sign : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val,← map_pow,D.sign_sq,map_one,Units.val_one]
  exact (sq_eq_one_iff.mp he).resolve_left fun h1 =>
    h.evenVector_ne_zero ⟨h.singular_reduced ha hs,D,Units.ext h1⟩ hs

/-- Cartan integers between two singular roots are even. The reflecting
representative need not stabilize the character. -/
theorem singular_cartan_even (ha : P.IsRoot α) (hb : P.IsRoot β)
    (hsa : α (P.evenVector δ) = 0) (hsb : β (P.evenVector δ) = 0)
    (E : VoganRealRootTriple P β) : ∃ m : ℤ, α E.coroot = 2 * (m : ℝ) := by
  let D := P.rootTriple h.1.1.isMinimal ha
  let F := E.translate D.reflection
  have hsf : P.compactRootAction D.reflection β (P.evenVector δ) = 0 := by
    rw [D.compactRootAction_reflection,LinearMap.sub_apply,LinearMap.smul_apply,hsa,hsb,
      smul_zero,sub_zero]
  have hf := h.singular_sign (P.compactRootAction_isRoot D.reflection hb) hsf F
  obtain ⟨n,hn⟩ := E.coroot_integral ha
  have hc : F.coroot = E.coroot + (-n) • D.coroot := by
    change P.compactSplitAction D.reflection E.coroot = _
    rw [D.compactSplitAction_reflection,hn,Int.cast_smul_eq_zsmul,neg_smul,sub_eq_add_neg]
  rw [F.sign_add_zsmul E D _ hc,map_mul,map_zpow,Units.val_mul,Units.val_zpow_eq_zpow_val,
    h.singular_sign hb hsb E,h.singular_sign ha hsa D] at hf
  rcases Int.even_or_odd' n with ⟨m,he|ho⟩
  · exact ⟨m,by rw [hn,he]; push_cast; rfl⟩
  · have hodd : Odd (-n) := by rw [ho]; exact Odd.neg ⟨m,rfl⟩
    rw [hodd.neg_one_zpow] at hf
    norm_num at hf

end VoganCharacterData.IsFineCompactLabel
end Langlands.RealReductive
