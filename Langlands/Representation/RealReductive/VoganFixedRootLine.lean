import Langlands.Representation.RealReductive.VoganGradingInvariant

/-! # Multiplicity one for a restricted root with a compact fixed vector -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {P : ParabolicPair R} {α : Module.Dual ℝ P.splitPart}
local notation "L" => R.lieAlgebra

namespace ParabolicPair

theorem sub_cartan_mem_split_of_zero (hp : P.IsMinimal) {z : L}
    (hz : (z : A) ∈ P.rootSpace 0) : ((z - R.lieCartan z : L) : A) ∈ P.splitPart := by
  have ht := CoefficientShift.lieCartan_mem_rootSpace P hz
  rw [neg_zero] at ht
  have h := (P.mem_rootSpace.mp ((P.rootSpace 0).sub_mem hz ht)).2
  apply hp _ (z - R.lieCartan z).property
  · change R.dagger ((z : A) - -R.dagger z) = (z : A) - -R.dagger z
    rw [sub_neg_eq_add,R.dagger.apply_add,R.dagger.apply_apply,add_comm]
  · intro H hH
    exact sub_eq_zero.mp (by simpa only [LinearMap.zero_apply,zero_smul] using! h ⟨H,hH⟩)

theorem HasCompactFixedVector.neg (hf : P.HasCompactFixedVector α) : P.HasCompactFixedVector (-α) := by
  obtain ⟨x,hx,hn,h⟩ := hf
  refine ⟨R.lieCartan x,CoefficientShift.lieCartan_mem_rootSpace P hx,?_,fun X hX => ?_⟩
  · intro he
    have he' : R.lieCartan (R.lieCartan x) = x := by
      apply Subtype.ext
      simp only [RealReductiveGroup.coe_lieCartan,map_neg,R.dagger.apply_apply,neg_neg]
    rw [he,map_zero] at he'
    exact hn he'.symm
  · have he := congrArg R.lieCartan (h X hX)
    rwa [R.lieCartan_bracket,R.mem_realKAlgebra_iff_lieCartan.mp X.property,map_zero] at he

end ParabolicPair

namespace VoganRealRootTriple
variable (D : VoganRealRootTriple P α)

/-- The positive vector is fixed by the compact centralizer of the split part. -/
def IsFixed : Prop := ∀ X ∈ P.compactZeroSpace, ⁅X.val,D.positive⁆ = 0

variable {D}

theorem IsFixed.zero_weight (hf : D.IsFixed) (hp : P.IsMinimal) {z : L}
    (hz : (z : A) ∈ P.rootSpace 0) : ∃ c : ℝ, ⁅D.positive,z⁆ = c • D.positive := by
  let H : P.splitPart := ⟨_,ParabolicPair.sub_cartan_mem_split_of_zero hp hz⟩
  have h1 : ⁅z + R.lieCartan z,D.positive⁆ = 0 :=
    hf (R.compactFold z) (ParabolicPair.compactFold_mem_zero hz)
  have h2 : ⁅z - R.lieCartan z,D.positive⁆ = α H • D.positive :=
    Subtype.ext ((P.mem_rootSpace.mp D.positive_mem).2 H)
  rw [add_lie] at h1
  rw [sub_lie] at h2
  refine ⟨-(2 : ℝ)⁻¹ * α H,?_⟩
  rw [mul_smul,← h2,eq_neg_of_add_eq_zero_right h1,sub_neg_eq_add,← two_smul ℝ,
    smul_smul,neg_mul,inv_mul_cancel₀ (two_ne_zero' ℝ),neg_one_smul,lie_skew]

/-- A compact-fixed normalized vector spans the restricted root space. -/
theorem IsFixed.spans (hf : D.IsFixed) (hp : P.IsMinimal) (ha : P.IsRoot α)
    {y : L} (hy : (y : A) ∈ P.rootSpace α) : ∃ c : ℝ, y = c • D.positive := by
  let E := D.positive
  let F := -R.lieCartan E
  have hE : (E : A) ∈ P.rootSpace α := D.positive_mem
  have hF : (F : A) ∈ P.rootSpace (-α) := D.negative_mem
  have he : ((⁅E,y⁆ : L) : A) ∈ P.rootSpace ((2 : ℝ) • α) := by
    rw [two_smul]; exact P.lie_mem_rootSpace hE hy
  have hf0 : ((⁅F,y⁆ : L) : A) ∈ P.rootSpace 0 := by
    simpa only [neg_add_cancel] using! P.lie_mem_rootSpace hF hy
  have h3 : ⁅E,⁅E,y⁆⁆ = 0 := by
    have h := P.lie_mem_rootSpace hE he
    rw [show α + (2 : ℝ) • α = (3 : ℝ) • α by module,
      P.rootSpace_three_eq_bot hp ha,Submodule.mem_bot] at h
    exact Subtype.ext h
  obtain ⟨c,hc⟩ := hf.zero_weight hp hf0
  have hef : ⁅E,F⁆ = D.neutral := D.isSl2Triple.lie_e_f
  change ⁅E,⁅F,y⁆⁆ = c • E at hc
  rw [leibniz_lie,hef,D.neutral_lie hy,D.coroot_value] at hc
  have hc' := congrArg (fun z : L => ⁅E,z⁆) hc
  change ⁅E,(2 : ℝ) • y + ⁅F,⁅E,y⁆⁆⁆ = ⁅E,c • E⁆ at hc'
  rw [lie_add,lie_smul,leibniz_lie,hef,h3,lie_zero,add_zero,D.neutral_lie he,
    LinearMap.smul_apply,smul_eq_mul,D.coroot_value,lie_smul,lie_self,smul_zero,← add_smul] at hc'
  have h0 : ⁅E,y⁆ = 0 := (smul_eq_zero.mp hc').resolve_left (by norm_num)
  rw [h0,lie_zero,add_zero] at hc
  exact ⟨(2 : ℝ)⁻¹ * c,by rw [mul_smul,← hc,inv_smul_smul₀ (two_ne_zero' ℝ)]⟩

end VoganRealRootTriple

namespace ParabolicPair.HasCompactFixedVector
variable (hf : P.HasCompactFixedVector α) (hp : P.IsMinimal) (ha : P.IsRoot α)
include hf hp ha

theorem exists_fixed : ∃ D : VoganRealRootTriple P α, D.IsFixed := by
  obtain ⟨y,hy,hn,h⟩ := hf
  obtain ⟨D,c,_,he⟩ := P.exists_rootTriple_smul hp ha.1 hy (fun hz => hn (Subtype.ext hz))
  exact ⟨D,fun X hX => by rw [he,lie_smul,h X hX,smul_zero]⟩

theorem fixed (D : VoganRealRootTriple P α) : D.IsFixed := by
  obtain ⟨T,hT⟩ := hf.exists_fixed hp ha
  obtain ⟨c,hc⟩ := hT.spans hp ha D.positive_mem
  intro X hX
  rw [hc,lie_smul,hT X hX,smul_zero]

theorem double_eq_bot : P.rootSpace ((2 : ℝ) • α) = ⊥ := by
  obtain ⟨D,hD⟩ := hf.exists_fixed hp ha
  refine eq_bot_iff.mpr fun x hx => ?_
  let y : L := ⟨x,(P.mem_rootSpace.mp hx).1⟩
  obtain ⟨E,F,hE,hF,he⟩ := P.double_root_bracket hp ha (Y := y) hx
  obtain ⟨c,hc⟩ := hD.spans hp ha hE
  obtain ⟨d,hd⟩ := hD.spans hp ha hF
  rw [hc,hd,smul_lie,lie_smul,lie_self,smul_zero,smul_zero] at he
  exact congrArg (fun z : L => z.val) he.symm

end ParabolicPair.HasCompactFixedVector
end Langlands.RealReductive
