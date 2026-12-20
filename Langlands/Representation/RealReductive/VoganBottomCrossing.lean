import Langlands.Representation.RealReductive.VoganBottomSeparation

/-! # A bottom weight estimate across compact root walls -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open VoganLieResolution VoganThetaParabolic
open private VoganLieResolution.adjointEquiv from
  Langlands.Representation.RealReductive.VoganCompactEstimate
open private VoganLieResolution.eigen_real from
  Langlands.Representation.RealReductive.VoganGradingDirection
open private VoganLieResolution.sum_selected from
  Langlands.Representation.RealReductive.VoganGradingSlices
open private VoganCharacterData.IsFineCompactLabel.trace_strict from
  Langlands.Representation.RealReductive.VoganBottomSeparation
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w i
namespace VoganLieResolution
variable {I : Type i} [Fintype I]

/-- Half the absolute weight contributed by directions of strictly opposite signs. -/
def crossingSum (d f : I → ℝ) : ℝ := (∑ i, if d i * f i < 0 then |f i| else 0) / 2

theorem crossingSum_eq (d f : I → ℝ) :
    crossingSum d f = halfPositiveSum f -
      (halfPositiveSum (fun i : {i // d i = 0} => f i.val) + positiveGradeTrace d f / 2) := by
  rw [crossingSum,halfPositiveSum,halfPositiveSum,positiveGradeTrace,
    VoganLieResolution.sum_selected (fun i => d i = 0) (fun i => max (f i) 0),← add_div,← sub_div,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases lt_trichotomy (d a) 0 with h|h|h
  · rcases le_or_gt (f a) 0 with l|l
    · simp [h.not_gt,h.ne,l,not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos h.le l)]
    · simp [h.not_gt,h.ne,l.le,abs_of_pos l,mul_neg_of_neg_of_pos h l]
  · simp [h]
  · rcases lt_or_ge (f a) 0 with l|l
    · simp [h,h.ne',l.le,abs_of_neg l,mul_neg_of_pos_of_neg h l]
    · simp [h,h.ne',l,not_lt.mpr (mul_nonneg h.le l)]

theorem crossingSum_inl_le {J : Type i} [Fintype J] (d f : I ⊕ J → ℝ) :
    crossingSum (fun i => d (.inl i)) (fun i => f (.inl i)) ≤ crossingSum d f := by
  simp only [crossingSum,Fintype.sum_sum_type]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by split <;> simp)

end VoganLieResolution

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual} {μ : VoganCompactType.{u,v,w} Q.levi.group}
local notation "Z" => γ.compactGradingPoint
local notation "B" => R.complexTraceForm
local notation "Ad" => R.compactPair.ad
local notation "j" => Q.compactLieInclusion
namespace VoganLieResolution.CompactFlag
variable (F : CompactFlag R)

/-- Real parts of the compact adjoint weights for this flag. -/
def grades (t : F.H) (i : Fin F.basis.n) : ℝ := (F.basis.w i t).re

theorem paired_grades {J : Type} (S : SymmetricWeightBasis R.kAlgebra.incl F.basis J)
    (t : F.H) (Y : R.realKAlgebra) (hY : t.val = R.compactTmul Complex.I Y) :
    IsRealAdBasis t.val F.basis.b (F.grades t) ∧
      IsRealAdBasis t.val.val S.b (fun i => (S.weight i t).re) := by
  have hs : R.complexDagger t.val.val = t.val.val := by
    rw [hY]; exact imaginaryCompact_selfAdjoint Y
  have hr (i) : (S.weight i t).im = 0 := VoganLieResolution.eigen_real hs (S.b.ne_zero i) (S.eigen t i)
  refine ⟨?_,S.realAdBasis t hr⟩
  intro i
  have hi : (F.basis.w i t).im = 0 := hr (.inl i)
  rw [grades,show ((F.basis.w i t).re : ℂ) = F.basis.w i t from Complex.ext rfl hi.symm]
  exact (LieModule.mem_weightSpace _ _).mp (F.basis.mem i) t

end VoganLieResolution.CompactFlag

namespace VoganCharacterData.IsFineCompactLabel
variable (hm : γ.IsFineCompactLabel Q P δ ν μ)
include hm

set_option maxHeartbeats 1000000 in
theorem bottom_strict_crossing (k : R.maximalCompact) (F : CompactFlag R) (D X : F.H)
    (hD : D.val = Z) (hX : X.val = Ad k (Z)) (hne : Ad k (Z) ≠ Z)
    (Y : Q.levi.group.kAlgebra) (hy : j Y = Ad k (Z))
    (x : μ.module.Space) (hx : x ≠ 0) (a : ℂ) (ha : μ.module.lieAction Y x = a • x) :
    (a + Q.transferTrace Y).re < hm.1.1.1.bottomValue.re + crossingSum (F.grades D) (F.grades X) := by
  let W : R.realKAlgebra := ⟨R.maximalCompactAdjoint k γ.gradingGenerator.val,
    R.maximalCompactAdjoint_mem_realKAlgebra k γ.gradingGenerator.property⟩
  have h : Q.HasRootGeometry γ.cartan γ.weight := hm.1.1.1
  obtain ⟨S⟩ := F.exists_symmetricWeightBasis
  obtain ⟨hd,he⟩ := F.paired_grades S D γ.gradingGenerator hD
  obtain ⟨hf,hg⟩ := F.paired_grades S X W hX
  rw [hD] at hd he
  rw [hX] at hf hg
  obtain ⟨b₀,hb⟩ := hd.zero_basis hf (j) Q.compactLieInclusion_injective h.compactLevi_eq_ker hy
  obtain ⟨c₀,hc⟩ := he.zero_basis hg Q.levi.complexInclusion Q.leviInclusion_injective h.levi_eq_ker
    (show Q.levi.complexInclusion Y.val = (Ad k (Z)).val from congrArg Subtype.val hy)
  have hu := hm.bottom_bound (X := W) hy hb hc hx ha
  have ht := h.twistedScalar_re hy hd hf he hg
  change (γ.leviScalar Q Y.val + Q.transferTrace Y).re = _ at ht
  let e := fun i => (S.weight i D).re
  let g := fun i => (S.weight i X).re
  have hp : crossingSum (F.grades D) (F.grades X) ≤ crossingSum e g := crossingSum_inl_le e g
  dsimp only [e,g] at hp
  rw [crossingSum_eq,crossingSum_eq,hd.half_eq_of_equiv hf (VoganLieResolution.adjointEquiv R.compactPair k) rfl,
    he.half_eq_of_equiv hg (R.complexAdjoint (k : G)) (pairAdjoint_eq_complexAdjoint R k (Z).val).symm] at hp
  rw [h.bottomValue_re hd he,Complex.add_re,crossingSum_eq,
    hd.half_eq_of_equiv hf (VoganLieResolution.adjointEquiv R.compactPair k) rfl]
  rw [Complex.sub_re] at hu
  rw [Complex.add_re] at ht
  linarith only [hu,ht,hp,VoganCharacterData.IsFineCompactLabel.trace_strict k hne]

end VoganCharacterData.IsFineCompactLabel
end Langlands.RealReductive
