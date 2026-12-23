import Langlands.Representation.RealReductive.CayleyRelativeFamily

/-! # Coverage by a strongly orthogonal family from the negative coroot tests -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive TensorProduct
namespace Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
open private isCartanRoot_neg from Langlands.Representation.RealReductive.CartanPositiveSystemExists
universe u v
set_option maxHeartbeats 2400000
open private re_root_coroot_eq_zero_of_lie_compactDirection_eq_zero from
  Langlands.Representation.RealReductive.RealCartanInverseCayleyTransport
open private tmul_one_ne_zero tmul_one_negative_mem_rootSpace from
  Langlands.Representation.RealReductive.RealCartanRankOneFixed
open private exists_int_of_lie_eq_smul not_isCartanRoot_two_smul from
  Langlands.Representation.RealReductive.CartanRootMultiplicity

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}

section RootString
variable {α γ : h →ₗ[ℝ] ℂ} (C : R.RealCartanRootTriple h α)

private theorem isSl2Triple_tmul : IsSl2Triple ((1 : ℂ) ⊗ₜ[ℝ] (C.coroot : R.lieAlgebra))
    ((1 : ℂ) ⊗ₜ[ℝ] C.positive) ((1 : ℂ) ⊗ₜ[ℝ] R.daggerLie C.positive) := by
  refine ⟨tmul_one_ne_zero C.isSl2Triple.h_ne_zero, ?_, ?_, ?_⟩
  · rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, C.bracket]
  · rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, C.isSl2Triple.lie_h_e_nsmul,
      two_nsmul, two_nsmul, TensorProduct.tmul_add]
  · rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, C.isSl2Triple.lie_h_f_nsmul,
      TensorProduct.tmul_neg, two_nsmul, two_nsmul, TensorProduct.tmul_add]

/-- A root outside the negative count has even coroot evaluation. -/
theorem exists_even_coroot_of_not_mem (hg : R.IsCartanRoot h γ)
    (hn : γ ∉ C.negativeCorootRoots) : ∃ m : ℤ, γ C.coroot = 2 * (m : ℂ) := by
  obtain ⟨Y,hY,hy⟩ := (R.cartanRootSpace h γ).ne_bot_iff.mp hg.2
  obtain ⟨k,hk⟩ := exists_int_of_lie_eq_smul R C.isSl2Triple_tmul hy
    ((R.mem_cartanRootSpace h).mp hY C.coroot)
  rcases Int.even_or_odd k with ⟨m,hm⟩ | ho
  · exact ⟨m,by rw [hk, hm, Int.cast_add, two_mul]⟩
  · apply (hn ⟨hg,?_⟩).elim
    rw [hk, mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I, ho.neg_one_zpow]

/-- Lower a Cartan root of positive weight for a real root triple. -/
theorem isCartanRoot_sub_of_coroot_pos (ha : R.IsRealCartanRoot h α)
    (hg : R.IsCartanRoot h γ) (hne : γ ≠ α) (hp : 0 < (γ C.coroot).re) :
    R.IsCartanRoot h (γ - α) := by
  obtain ⟨Y,hY,hy⟩ := (R.cartanRootSpace h γ).ne_bot_iff.mp hg.2
  let F := (1 : ℂ) ⊗ₜ[ℝ] R.daggerLie C.positive
  have hFY : ⁅F,Y⁆ ≠ 0 := by
    intro hz
    have hv : C.isSl2Triple_tmul.symm.HasPrimitiveVectorWith Y (-(γ C.coroot)) := by
      refine ⟨hy,?_,hz⟩
      rw [neg_lie, (R.mem_cartanRootSpace h).mp hY, neg_smul]
    obtain ⟨n,hn⟩ := hv.exists_nat
    have he := congrArg Complex.re hn
    rw [Complex.neg_re,Complex.natCast_re] at he
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨sub_ne_zero.mpr hne, (R.cartanRootSpace h (γ - α)).ne_bot_iff.mpr ⟨_,?_,hFY⟩⟩
  simpa only [sub_eq_add_neg, add_comm] using
    R.lie_mem_cartanRootSpace_add (tmul_one_negative_mem_rootSpace C ha) hY
end RootString

variable {n : ℕ} (hh : R.IsThetaStableCartan h) (α : Fin n → h →ₗ[ℝ] ℂ)
  (C : ∀ i, R.RealCartanRootTriple h (α i)) (hr : ∀ i, R.IsRealCartanRoot h (α i))
  (ho : Pairwise fun i j => R.AreStronglyOrthogonalCartanRoots h (α i) (α j))

include hr ho in
theorem coroot_orthogonal_of_pairwise {i j : Fin n} (hij : i ≠ j) : α i (C j).coroot = 0 := by
  obtain ⟨ha,hs,hna,hns⟩ := ho hij
  have hc := (C i).lie_compactDirection_positive_eq_zero_of_strong_orthogonality
    (C j) (hr i) (hr j) ha hs hna hns
  exact Complex.ext (re_root_coroot_eq_zero_of_lie_compactDirection_eq_zero (C i) (C j) hc)
    ((hr i).2 _)

include hh hr ho in
private theorem cover_of_nonneg_even (i : Fin n) (p : (h →ₗ[ℝ] ℂ) → Prop)
    (hs : ∀ β, p β → p (β - α i))
    (hz : ∀ β, R.IsCartanRoot h β → p β → β (C i).coroot = 0 → ∃ j, β = α j ∨ β = -α j)
    (m : ℕ) (γ : h →ₗ[ℝ] ℂ) (hg : R.IsCartanRoot h γ) (hp : p γ)
    (he : γ (C i).coroot = 2 * (m : ℂ)) : ∃ j, γ = α j ∨ γ = -α j := by
  induction m generalizing γ with
  | zero => exact hz γ hg hp (by simpa using he)
  | succ m ih =>
    by_cases hi : γ = α i
    · exact ⟨i,.inl hi⟩
    have hpos : 0 < (γ (C i).coroot).re := by
      rw [he, ← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      positivity
    have hsub := (C i).isCartanRoot_sub_of_coroot_pos (hr i) hg hi hpos
    have hv : α i (C i).coroot = 2 := Complex.ext (C i).coroot_value ((hr i).2 _)
    obtain ⟨j,hj⟩ := ih _ hsub (hs γ hp) (by rw [LinearMap.sub_apply,he,hv,Nat.cast_succ]; ring)
    by_cases hij : i = j
    · subst j
      rcases hj with h₁|h₂
      · exact (not_isCartanRoot_two_smul R hh (hr i).1
          (by rw [two_smul, ← sub_eq_iff_eq_add.mp h₁]; exact hg)).elim
      · exact (hg.1 (by rw [sub_eq_iff_eq_add.mp h₂,neg_add_cancel])).elim
    rcases hj with h₁|h₂
    · apply ((ho hij).2.2.1 ?_).elim
      rw [add_comm, ← sub_eq_iff_eq_add.mp h₁]
      exact hg
    · apply ((ho hij).2.2.2 ?_).elim
      rw [sub_eq_add_neg, add_comm, ← sub_eq_iff_eq_add.mp h₂]
      exact hg

include hh hr ho in
/-- Among the roots vanishing on `U`, it suffices to exclude roots in
all the coroot kernels and those in the negative count for some coroot. -/
theorem cover_of_regularOnNegativeCorootRoots (U : Set h) (hu : ∀ i, ∀ X ∈ U, α i X = 0)
    (hzero : ∀ γ, R.IsCartanRoot h γ → (∀ X ∈ U, γ X = 0) →
      (∀ i, γ (C i).coroot = 0) → False)
    (hneg : ∀ i, ∀ γ ∈ (C i).negativeCorootRoots, (∀ X ∈ U, γ X = 0) → False)
    (γ : h →ₗ[ℝ] ℂ) (hg : R.IsCartanRoot h γ) (hz : ∀ X ∈ U, γ X = 0) :
    ∃ j, γ = α j ∨ γ = -α j := by
  suffices hs : ∀ s : Finset (Fin n), ∀ β, R.IsCartanRoot h β → (∀ X ∈ U, β X = 0) →
      (∀ j ∉ s, β (C j).coroot = 0) → ∃ j, β = α j ∨ β = -α j from
    hs Finset.univ _ hg hz (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun β hb hv hf => (hzero β hb hv (fun j => hf j (by simp))).elim
  | @insert i s _ ih =>
    intro β hb hv hf
    let p := fun δ : h →ₗ[ℝ] ℂ => (∀ X ∈ U, δ X = 0) ∧ (∀ j ∉ insert i s, δ (C j).coroot = 0)
    have hs : ∀ δ, p δ → p (δ - α i) := by
      intro δ hd
      refine ⟨fun X hX => ?_,fun j hj => ?_⟩
      · rw [LinearMap.sub_apply,hd.1 X hX,hu i X hX,sub_zero]
      · have hij : i ≠ j := fun he => hj (he ▸ Finset.mem_insert_self _ _)
        rw [LinearMap.sub_apply,hd.2 j hj,coroot_orthogonal_of_pairwise α C hr ho hij,sub_zero]
    have hk : ∀ δ, R.IsCartanRoot h δ → p δ → δ (C i).coroot = 0 → ∃ j, δ = α j ∨ δ = -α j := by
      intro δ hd hp he
      apply ih δ hd hp.1
      intro j hj
      by_cases hji : j = i
      · rwa [hji]
      exact hp.2 j (by simp [hji,hj])
    obtain ⟨m,hm⟩ := (C i).exists_even_coroot_of_not_mem hb (fun h => hneg i β h hv)
    cases m with
    | ofNat m =>
      exact cover_of_nonneg_even hh α C hr ho i p hs hk m β hb ⟨hv,hf⟩ (by simpa using hm)
    | negSucc m =>
      have hp : p (-β) := ⟨fun X hX => by simp [hv X hX], fun j hj => by simp [hf j hj]⟩
      obtain ⟨j,hj⟩ := cover_of_nonneg_even hh α C hr ho i p hs hk (m+1) (-β)
        (isCartanRoot_neg hh hb) hp (by rw [LinearMap.neg_apply, hm, Int.cast_negSucc, Nat.cast_succ]; ring)
      exact ⟨j,by simpa only [neg_eq_iff_eq_neg, neg_neg, or_comm] using hj⟩

end Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple

namespace Langlands.RealReductive.ParabolicPair
universe u v
open RealReductiveGroup RealCartanRootTriple
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {n : ℕ} (S : ParabolicPair R) (hh : R.IsThetaStableCartan h)
  (hS : S.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (α : Fin n → h →ₗ[ℝ] ℂ) (C : ∀ i, R.RealCartanRootTriple h (α i))
  (hr : ∀ i, R.IsRealCartanRoot h (α i))
  (ho : Pairwise fun i j => R.AreStronglyOrthogonalCartanRoots h (α i) (α j))
set_option maxHeartbeats 2000000

include hS hr ho in
theorem vanishesOnSplitPart_of_coroots {γ : h →ₗ[ℝ] ℂ}
    (hk : S.VanishesOnSplitKernel α γ) (hc : ∀ i, γ (C i).coroot = 0)
    (Z : h) (hZ : ((Z : R.lieAlgebra) : A) ∈ S.splitPart) : γ Z = 0 := by
  let Y : S.splitPart := ∑ i, ((α i Z).re / 2) • (C i).corootInSplitPart S hS
  have he (j : Fin n) : S.splitRestriction hS (α j) Y = (α j Z).re := by
    unfold Y
    rw [map_sum, Finset.sum_eq_single j]
    · rw [map_smul, smul_eq_mul]
      change _ * (α j (C j).coroot).re = _
      rw [(C j).coroot_value]
      ring
    · intro i _ hij
      rw [map_smul]
      change _ • (α j (C i).coroot).re = _
      rw [coroot_orthogonal_of_pairwise α C hr ho hij.symm, Complex.zero_re, smul_zero]
    · simp
  have hv : γ (S.splitInCartan hS Y) = 0 := by
    unfold Y
    rw [map_sum,map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul,map_smul]
    change _ • γ (C i).coroot = 0
    rw [hc,smul_zero]
  have hp := hk (Z - S.splitInCartan hS Y) (S.splitPart.sub_mem hZ Y.prop) (fun i => by
    rw [map_sub,Complex.sub_re,sub_eq_zero]; exact (he i).symm)
  rwa [map_sub,hv,sub_zero] at hp

/-- Construct the relative family by testing only roots of the original
Levi and the negative counts over the common split kernel. -/
def relativeCorootFamilyOfNegativeTests (X : h) (hx : (X : R.lieAlgebra) ∈ R.realKAlgebra)
    (hzero : ∀ γ, R.IsCartanRoot h γ →
      (∀ Z : h, ((Z : R.lieAlgebra) : A) ∈ S.splitPart → γ Z = 0) → γ X ≠ 0)
    (hneg : ∀ i, ∀ γ ∈ (C i).negativeCorootRoots, S.VanishesOnSplitKernel α γ → γ X ≠ 0) :
    S.RelativeCorootFamily n where
  h := h
  hh := hh
  hS := hS
  α := α
  C := C
  hr := hr
  ho := ho
  X := X
  hx := hx
  hcov := by
    let K := {Z : h | ((Z : R.lieAlgebra) : A) ∈ S.splitPart ∧ ∀ i, (α i Z).re = 0}
    have hv {β : h →ₗ[ℝ] ℂ} (hp : ∀ Z ∈ insert X K, β Z = 0) : S.VanishesOnSplitKernel α β :=
      fun Z hz hi => hp Z (Set.mem_insert_of_mem _ ⟨hz,hi⟩)
    intro γ hg hz hk
    apply cover_of_regularOnNegativeCorootRoots hh α C hr ho (insert X K) _ _ _ γ hg
    · rintro Z (rfl|hZ)
      · exact hz
      exact hk _ hZ.1 hZ.2
    · rintro i Z (rfl|hZ)
      · exact Complex.ext (cartanRoot_re_eq_zero_of_mem_realKAlgebra hh (hr i).1 _ hx) ((hr i).2 _)
      exact Complex.ext (hZ.2 i) ((hr i).2 _)
    · intro β hb hp hc
      exact hzero β hb (S.vanishesOnSplitPart_of_coroots hS α C hr ho (hv hp) hc)
        (hp X (Set.mem_insert _ _))
    · exact fun i β hb hp => hneg i β hb (hv hp) (hp X (Set.mem_insert _ _))

end Langlands.RealReductive.ParabolicPair
