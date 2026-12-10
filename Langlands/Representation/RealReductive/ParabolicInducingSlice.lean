import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.InductionExtension

/-! # The parabolic inducing subgroup on the zero group -/

noncomputable section

open Filter Topology
open Langlands.LinearLieGroup Langlands.Shimura

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- Every continuous real character of `G` is trivial on the nilradical subgroup `N`. -/
theorem character_eq_one_of_mem_nilradicalSubgroup (χ : G →* ℝˣ) (hχ : Continuous χ)
    {n : G} (hn : n ∈ P.nilradicalSubgroup) : χ n = 1 := by
  let a := R.exp P.regularLie
  have ha : R.toUnits a = P.regularUnit := R.toUnits_exp _
  let seq := fun m : ℕ => (a ^ m)⁻¹ * n * a ^ m
  have hcontract :=
    (mem_contractionSubgroup.mp (P.toUnits_mem_contractUnits_of_mem_nilradicalSubgroup hn)).2
  simp only [MulAut.conj_apply, inv_inv] at hcontract
  have hseq : Tendsto seq atTop (𝓝 1) := by
    rw [R.isEmbedding.tendsto_nhds_iff]
    simpa only [seq, Function.comp_def, map_mul, map_one, map_inv, map_pow, ha] using hcontract
  have h := (hχ.tendsto 1).comp hseq
  have he : (χ : G → ℝˣ) ∘ seq = fun _ => χ n := by
    funext m
    simp [seq, mul_comm, mul_left_comm]
  rw [he, map_one] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

/-- The nilradical subgroup is contained in the zero group. -/
theorem nilradicalSubgroup_le_zeroGroup : P.nilradicalSubgroup ≤ R.zeroGroup := by
  intro n hn
  rw [R.mem_zeroGroup]
  intro χ hχ
  rw [P.character_eq_one_of_mem_nilradicalSubgroup χ hχ hn, one_pow]

/-- The Levi factor `MA ∩ ⁰G`, viewed as a subgroup of `⁰G`. -/
abbrev leviSlice : Subgroup R.zeroGroup := P.leviSubgroup.subgroupOf R.zeroGroup

/-- The inducing subgroup `MAN ∩ ⁰G`, viewed as a subgroup of `⁰G`. -/
abbrev inducingSlice : Subgroup R.zeroGroup := P.inducingSubgroup.subgroupOf R.zeroGroup

theorem isClosed_leviSlice : IsClosed (P.leviSlice : Set R.zeroGroup) :=
  P.isClosed_leviSubgroup.preimage continuous_subtype_val

theorem isClosed_inducingSlice : IsClosed (P.inducingSlice : Set R.zeroGroup) :=
  P.isClosed_inducingSubgroup.preimage continuous_subtype_val

/-- Multiplication `z n` identifies `(MA ∩ ⁰G) × N` homeomorphically with `MAN ∩ ⁰G`. -/
def inducingSliceHomeomorph : (P.leviSlice × P.nilradicalSubgroup) ≃ₜ P.inducingSlice := by
  let mulSlice (x : P.leviSlice × P.nilradicalSubgroup) : P.inducingSlice :=
    ⟨x.1.1 * ⟨x.2, P.nilradicalSubgroup_le_zeroGroup x.2.2⟩,
      P.inducingSubgroup.mul_mem (P.leviSubgroup_le_inducingSubgroup x.1.2)
        (P.nilradicalSubgroup_le_inducingSubgroup x.2.2)⟩
  let toInducing (s : P.inducingSlice) : P.inducingSubgroup := ⟨s.1, s.2⟩
  let z (s : P.inducingSlice) : P.leviSubgroup := P.inducingLevi (toInducing s)
  let n (s : P.inducingSlice) : G := (z s : G)⁻¹ * (s : R.zeroGroup)
  have hn (s : P.inducingSlice) : n s ∈ P.nilradicalSubgroup := by
    obtain ⟨z', hz', n', hn', h⟩ := P.exists_eq_mul_of_mem_inducingSubgroup s.property
    change z' * n' = ((s : R.zeroGroup) : G) at h
    have hz : (z s : G) = z' := P.inducingLevi_eq (s := toInducing s) hz' hn' h
    change (z s : G)⁻¹ * (s : R.zeroGroup) ∈ P.nilradicalSubgroup
    rwa [hz, ← h, inv_mul_cancel_left]
  have hz0 (s : P.inducingSlice) : (z s : G) ∈ R.zeroGroup := by
    have he : (z s : G) = (s : R.zeroGroup) * (n s)⁻¹ := by simp [n]
    rw [he]
    exact R.zeroGroup.mul_mem s.1.2 (R.zeroGroup.inv_mem (P.nilradicalSubgroup_le_zeroGroup (hn s)))
  let invSlice (s : P.inducingSlice) : P.leviSlice × P.nilradicalSubgroup :=
    (⟨⟨z s, hz0 s⟩, (z s).2⟩, ⟨n s, hn s⟩)
  have hto : Continuous toInducing :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hz : Continuous (fun s => (z s : G)) :=
    continuous_subtype_val.comp (P.continuous_inducingLevi.comp hto)
  refine
    { toFun := mulSlice
      invFun := invSlice
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro x
    have he : (z (mulSlice x) : G) = (x.1.1 : G) :=
      P.inducingLevi_eq (s := toInducing (mulSlice x)) x.1.2 x.2.2 rfl
    apply Prod.ext
    · exact Subtype.ext (Subtype.ext he)
    · apply Subtype.ext
      change (z (mulSlice x) : G)⁻¹ * ((x.1.1 : G) * x.2) = _
      rw [he, inv_mul_cancel_left]
  · intro s
    apply Subtype.ext
    apply Subtype.ext
    change (z s : G) * ((z s : G)⁻¹ * (s : R.zeroGroup)) = _
    exact mul_inv_cancel_left _ _
  · exact ((continuous_subtype_val.comp continuous_fst).mul
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).subtype_mk _
  · exact ((hz.subtype_mk _).subtype_mk _).prodMk
      ((hz.inv.mul (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)

@[simp] theorem coe_inducingSliceHomeomorph_apply (x : P.leviSlice × P.nilradicalSubgroup) :
    ((P.inducingSliceHomeomorph x : R.zeroGroup) : G) = (x.1.1 : G) * x.2 :=
  rfl

/-- The decomposition `⁰G = K · (MA ∩ ⁰G) · N`. -/
theorem exists_eq_compact_mul_leviSlice_mul_nilradical (g : R.zeroGroup) :
    ∃ (k : R.maximalCompact) (z : P.leviSlice) (n : P.nilradicalSubgroup),
      (k : G) * (z.1 : G) * (n : G) = g := by
  obtain ⟨k, s, h⟩ := P.exists_compact_mul_inducing (g : G)
  have hs : (s : G) ∈ R.zeroGroup := by
    have he : (s : G) = (k : G)⁻¹ * (g : G) := by rw [← h, inv_mul_cancel_left]
    rw [he]
    exact R.zeroGroup.mul_mem (R.zeroGroup.inv_mem (R.maximalCompact_le_zeroGroup k.2)) g.2
  let s₀ : P.inducingSlice := ⟨⟨s, hs⟩, s.2⟩
  obtain ⟨⟨z, n⟩, hprod⟩ := P.inducingSliceHomeomorph.surjective s₀
  have he := congrArg (fun t : P.inducingSlice => ((t : R.zeroGroup) : G)) hprod
  rw [P.coe_inducingSliceHomeomorph_apply] at he
  exact ⟨k, z, n, by rw [mul_assoc, he]; exact h⟩

end Langlands.RealReductive.ParabolicPair
