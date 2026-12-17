import Langlands.Representation.RealReductive.VoganGradingDirection
import Langlands.Representation.RealReductive.VoganCoefficientOperators
import Langlands.Representation.RealReductive.ParabolicContraction

/-! # The compact centralizer of the split part and the grading bound -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open LieAlgebra VoganLieResolution
open scoped TensorProduct Real
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
local notation "L" => R.complexLieAlgebra

namespace VoganCompactType
variable (μ : VoganCompactType.{u,v,w} R) (X : R.realKAlgebra)
local notation "D" => μ.compactDifferential X

theorem differential_eigen_re {a : ℂ} {x : μ.module.Space} (hx : x ≠ 0)
    (he : D x = a • x) : a.re = 0 := by
  by_contra ha
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  let c := μ.rightCoefficient l x
  let t := ‖c‖ / a.re
  have h := c.norm_coe_le_norm (R.maximalCompactOneParameter X.property t)
  change ‖l (μ.module.groupAction _ x)‖ ≤ ‖c‖ at h
  have h0 : (D - a • 1) x = 0 := by simp [he]
  rw [μ.action_of_eigen X x a h0,map_smul,hl,smul_eq_mul,mul_one,Complex.norm_exp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    show t * a.re = ‖c‖ from div_mul_cancel₀ _ ha] at h
  linarith [Real.add_one_le_exp ‖c‖]

theorem differential_zero_of_spectrum
    (hs : ∀ (a : ℂ) (x : μ.module.Space), x ≠ 0 → D x = a • x → a = 0) : D = 0 := by
  apply LinearMap.ext
  intro x
  change D x = 0
  by_contra hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hn
  let c := μ.rightCoefficient l x
  let t := ‖c‖ + 1
  have ht : 0 < t := by unfold t; positivity
  have he : μ.compactDifferential (t • X) = (t : ℂ) • D := by
    rw [Complex.coe_smul]; exact μ.differentialLinear.map_smul t X
  have hq := μ.quarter_turn (t • X) (by
    intro a y hy ha
    rw [he,LinearMap.smul_apply] at ha
    have hz : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have h := hs ((t : ℂ)⁻¹ * a) y hy (by rw [mul_smul,← ha,inv_smul_smul₀ hz])
    exact Or.inl ((mul_eq_zero.mp h).resolve_left (inv_ne_zero hz)))
  let g := R.maximalCompactOneParameter (t • X).property
  have h := congrArg (fun f : Module.End ℂ μ.module.Space => l (f x)) hq
  change l (μ.compactDifferential (t • X) x) = _ at h
  rw [he,LinearMap.smul_apply,map_smul,hl,smul_eq_mul,mul_one,LinearMap.smul_apply,
    map_smul,smul_eq_mul,LinearMap.sub_apply,map_sub] at h
  have hb := norm_sub_le (c (g (π / 2))) (c (g (-π / 2)))
  have hc := hb.trans (add_le_add (c.norm_coe_le_norm _) (c.norm_coe_le_norm _))
  have h' := congrArg norm h
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,norm_mul,norm_inv,Complex.norm_two] at h'
  change t = (2 : ℝ)⁻¹ * ‖c (g (π / 2)) - c (g (-π / 2))‖ at h'
  unfold t at h'
  linarith

variable {μ X}

theorem MeetsGradingBound.differential_zero (hm : μ.MeetsGradingBound.{0,0})
    (hd : X.val ∈ derivedSeries ℝ R.lieAlgebra 1)
    (hk : HasSmallKernel (R.compactTmul Complex.I X) 0) : D = 0 := by
  apply μ.differential_zero_of_spectrum X
  intro a x hx he
  have hi : R.compactTmul Complex.I X = Complex.I • R.compactTmul 1 X := by
    apply Subtype.ext
    change Complex.I ⊗ₜ[ℝ] X.val = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] X.val)
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  have h := hm.abs_eigen_re_le hd (le_refl 0) hk hx (a := Complex.I * a) (by
    rw [hi,map_smul,LinearMap.smul_apply,mul_smul,← he]; rfl)
  rw [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,abs_neg,zero_div] at h
  exact Complex.ext (μ.differential_eigen_re X hx he) (abs_nonpos_iff.mp h)

end VoganCompactType

namespace ParabolicPair
variable (P : ParabolicPair R)

/-- Real compact directions of restricted weight zero. -/
def compactZeroSpace : Submodule ℝ R.realKAlgebra :=
  (P.rootSpace 0).comap (R.lieAlgebra.toSubmodule.subtype.comp R.realKAlgebra.toSubmodule.subtype)

variable {P}

theorem compactZeroSpace_lie {X : R.realKAlgebra} (hX : X ∈ P.compactZeroSpace)
    {Y : R.lieAlgebra} (hY : (Y : A) ∈ P.splitPart) : ⁅X.val,Y⁆ = 0 := by
  have he : ⁅Y,X.val⁆ = (0 : Module.Dual ℝ P.splitPart) ⟨Y,hY⟩ • X.val :=
    Subtype.ext ((P.mem_rootSpace.mp hX).2 ⟨Y,hY⟩)
  rw [← lie_skew,he,LinearMap.zero_apply,zero_smul,neg_zero]

theorem minusSpace_centralizer_parts {H : R.lieAlgebra} {y : L}
    (hy : y ∈ minusSpace R) (hc : ⁅(1 : ℂ) ⊗ₜ[ℝ] H,y⁆ = 0) :
    ∃ U V : R.lieAlgebra, y = (1 : ℂ) ⊗ₜ[ℝ] U + Complex.I ⊗ₜ[ℝ] V ∧
      U ∈ R.pSpace ∧ V ∈ R.pSpace ∧ ⁅H,U⁆ = 0 ∧ ⁅H,V⁆ = 0 := by
  obtain ⟨U,V,rfl⟩ := R.exists_eq_one_tmul_add_I_tmul y
  change R.complexLieCartan _ = -_ at hy
  rw [lie_add ((1 : ℂ) ⊗ₜ[ℝ] H),ExtendScalars.bracket_tmul,
    ExtendScalars.bracket_tmul,one_mul,one_mul] at hc
  refine ⟨U,V,rfl,R.mem_pSpace_iff_lieCartan.mpr ?_,R.mem_pSpace_iff_lieCartan.mpr ?_,?_,?_⟩
  · simpa [R.complexLieCartan_tmul] using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hy
  · simpa [R.complexLieCartan_tmul] using congrArg (R.complexLieAlgebraCoefficient Complex.imLm) hy
  · simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hc
  · simpa using congrArg (R.complexLieAlgebraCoefficient Complex.imLm) hc

set_option maxHeartbeats 500000 in
theorem smallKernel_of_compactZeroSpace (hp : P.IsMinimal) {X : R.realKAlgebra}
    (hX : X ∈ P.compactZeroSpace) : HasSmallKernel (R.compactTmul Complex.I X) 0 := by
  have hH : P.regularLie ∈ R.pSpace := R.mem_pSpace.mpr (P.dagger_eq _ P.regular_mem)
  refine ⟨(1 : ℂ) ⊗ₜ[ℝ] P.regularLie,?_,?_,fun r hr => ⟨⊥,by simp,?_⟩⟩
  · change R.complexLieCartan _ = -_
    rw [R.complexLieCartan_tmul,R.mem_pSpace_iff_lieCartan.mp hH,TensorProduct.tmul_neg]
  · change ⁅Complex.I ⊗ₜ[ℝ] X.val,(1 : ℂ) ⊗ₜ[ℝ] P.regularLie⁆ = 0
    rw [ExtendScalars.bracket_tmul,compactZeroSpace_lie hX (Y := P.regularLie) P.regular_mem,
      TensorProduct.tmul_zero]
  intro y he hy hc
  have hmem (Y : R.lieAlgebra) (hY : Y ∈ R.pSpace) (h : ⁅P.regularLie,Y⁆ = 0) : ⁅X.val,Y⁆ = 0 := by
    apply compactZeroSpace_lie hX
    have hh := congrArg Subtype.val h
    change P.regular * (Y : A) - (Y : A) * P.regular = 0 at hh
    exact hp Y Y.property (R.mem_pSpace.mp hY) (P.regular_spec Y Y.property (sub_eq_zero.mp hh))
  obtain ⟨U,V,h,hU,hV,h1,h2⟩ := minusSpace_centralizer_parts hy hc
  have hz : ⁅Complex.I ⊗ₜ[ℝ] X.val,y⁆ = 0 := by
    rw [h,lie_add (Complex.I ⊗ₜ[ℝ] X.val),ExtendScalars.bracket_tmul,ExtendScalars.bracket_tmul,
      hmem U hU h1,hmem V hV h2,TensorProduct.tmul_zero,TensorProduct.tmul_zero,add_zero]
  exact (smul_eq_zero.mp (he.symm.trans hz)).resolve_left (Complex.ofReal_ne_zero.mpr hr)

theorem differential_zero_of_compactZeroSpace (hp : P.IsMinimal) {X : R.realKAlgebra}
    (hX : X ∈ P.compactZeroSpace) (hd : X.val ∈ derivedSeries ℝ R.lieAlgebra 1)
    {μ : VoganCompactType.{u,v,w} R} (hm : μ.MeetsGradingBound.{0,0}) :
    μ.compactDifferential X = 0 :=
  hm.differential_zero hd (smallKernel_of_compactZeroSpace hp hX)

end ParabolicPair
end Langlands.RealReductive
