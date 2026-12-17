import Langlands.Representation.RealReductive.VoganBottomCentral
import Langlands.Representation.RealReductive.VoganFineGrading

/-! # Removing the central scalar in the compact Levi grading bound -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open LieAlgebra VoganLieResolution
open scoped TensorProduct
open private RealReductiveGroup.lieCartan_involutive from
  Langlands.Representation.RealReductive.ExteriorCartanInvolution
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace RealReductiveGroup
local notation "L" => R.lieAlgebra

theorem compact_central_part (X : R.realKAlgebra) :
    ∃ C : R.realKAlgebra, C.val ∈ center ℝ (L) ∧ X.val - C.val ∈ derivedSeries ℝ (L) 1 := by
  obtain ⟨c,hc,d,hd,he⟩ := R.exists_add_mem_center_mem_derived X.val
  have hh : R.lieCartan c ∈ center ℝ (L) := by
    apply (LieModule.mem_maxTrivSubmodule ℝ _ _ _).mpr
    intro y
    have hz := (LieModule.mem_maxTrivSubmodule ℝ _ _ _).mp hc (R.lieCartan y)
    rw [← RealReductiveGroup.lieCartan_involutive R y,← R.lieCartan_bracket,hz,map_zero]
  refine ⟨(2 : ℝ)⁻¹ • R.compactFold c,
    (center ℝ (L)).smul_mem _ ((center ℝ (L)).add_mem hc hh),?_⟩
  have hf : X.val - ((2 : ℝ)⁻¹ • R.compactFold c).val = (2 : ℝ)⁻¹ • (d + R.lieCartan d) := by
    change X.val - (2 : ℝ)⁻¹ • (c + R.lieCartan c) = _
    rw [sub_eq_iff_eq_add,← smul_add,add_comm (d + _),add_add_add_comm,← map_add,← he,
      R.mem_realKAlgebra_iff_lieCartan.mp X.property,← two_smul ℝ,inv_smul_smul₀ (two_ne_zero' ℝ)]
  rw [hf]
  exact (derivedSeries ℝ (L) 1).smul_mem _ ((derivedSeries ℝ (L) 1).add_mem hd (R.lieCartan_mem_derived hd))

theorem imaginary_central (C : R.realKAlgebra) (hc : C.val ∈ center ℝ (L))
    (y : R.complexLieAlgebra) : ⁅(R.compactTmul Complex.I C).val,y⁆ = 0 := by
  induction y using TensorProduct.inductionOn with
  | tmul a y =>
    change ⁅Complex.I ⊗ₜ[ℝ] C.val,a ⊗ₜ[ℝ] y⁆ = 0
    rw [ExtendScalars.bracket_tmul,← lie_skew,(LieModule.mem_maxTrivSubmodule ℝ _ _ _).mp hc y,
      neg_zero,TensorProduct.tmul_zero]
  | add x y h k => rw [lie_add (R.compactTmul Complex.I C).val (x : R.complexLieAlgebra) (y : R.complexLieAlgebra),h,k,add_zero]
end RealReductiveGroup

variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual} {μ : VoganCompactType.{u,v,w} Q.levi.group}
local notation "L" => Q.levi.group
local notation "Z" => γ.compactGradingPoint
local notation "ι" => Q.levi.group.compactTmul Complex.I

namespace VoganThetaParabolic

theorem imaginary_of_inclusion {Y : (L).kAlgebra} {X : R.realKAlgebra}
    (he : Q.compactLieInclusion Y = R.compactTmul Complex.I X) : ∃ y, Y = ι y := by
  have h : Q.levi.complexInclusion Y.val = Complex.I ⊗ₜ[ℝ] X.val := congrArg Subtype.val he
  have hm : (X.val : A) ∈ (L).lieAlgebra := by
    obtain ⟨U,V,hv⟩ := (L).exists_eq_one_tmul_add_I_tmul Y.val
    rw [hv,map_add,RealReductiveSubgroup.complexInclusion_tmul,
      RealReductiveSubgroup.complexInclusion_tmul] at h
    have hh := congrArg (R.complexLieAlgebraCoefficient Complex.imLm) h
    simp only [map_add,RealReductiveGroup.complexLieAlgebraCoefficient_tmul] at hh
    change (0 : ℝ) • Q.levi.lieInclusion U + (1 : ℝ) • Q.levi.lieInclusion V = (1 : ℝ) • X.val at hh
    simp only [zero_smul,one_smul,zero_add] at hh
    rw [← hh]; exact V.property
  let y : (L).lieAlgebra := ⟨X.val,hm⟩
  have hy : y ∈ (L).realKAlgebra := by
    rw [(L).mem_realKAlgebra,Q.levi.dagger_eq]; exact R.mem_realKAlgebra.mp X.property
  exact ⟨⟨_,hy⟩,Q.compactLieInclusion_injective he⟩

namespace HasRootGeometry
variable (h : Q.HasRootGeometry γ.cartan γ.weight)

/-- The compact bottom eigenvalue, including the determinant shift. -/
def bottomValue : ℂ :=
  let Y := (h.compactLift (lie_self (Z))).choose
  γ.leviScalar Q Y.val + Q.transferTrace Y

theorem bottomValue_eq (Y : (L).kAlgebra) (hy : Q.compactLieInclusion Y = Z) :
    h.bottomValue = γ.leviScalar Q Y.val + Q.transferTrace Y := by
  have he := Q.compactLieInclusion_injective ((h.compactLift (lie_self (Z))).choose_spec.trans hy.symm)
  unfold bottomValue
  rw [he]

include h in
theorem lift_central {y : (L).realKAlgebra} (hy : Q.compactLieInclusion (ι y) = Z) :
    y.val ∈ center ℝ (L).lieAlgebra := by
  apply (LieModule.mem_maxTrivSubmodule ℝ _ _ _).mpr
  intro u
  have hm : Q.levi.complexInclusion ((1 : ℂ) ⊗ₜ[ℝ] u) ∈ LinearMap.range Q.levi.complexInclusion.toLinearMap :=
    ⟨_,rfl⟩
  have he : Q.levi.complexInclusion (Complex.I ⊗ₜ[ℝ] y.val) = (Z).val := congrArg Subtype.val hy
  rw [h.levi_eq_ker,LinearMap.mem_ker,ad_apply,← he,← LieHom.map_lie,
    ExtendScalars.bracket_tmul,mul_one,← map_zero Q.levi.complexInclusion] at hm
  have hh := congrArg ((L).complexLieAlgebraCoefficient Complex.imLm) (Q.leviInclusion_injective hm)
  rw [RealReductiveGroup.complexLieAlgebraCoefficient_tmul,map_zero,
    show Complex.imLm Complex.I = 1 from rfl,one_smul] at hh
  rw [← lie_skew,hh,neg_zero]
end HasRootGeometry
end VoganThetaParabolic

namespace VoganCharacterData.IsFineCompactLabel
variable (hm : γ.IsFineCompactLabel Q P δ ν μ)
include hm

theorem bottom_scalar (Y : (L).kAlgebra) (hy : Q.compactLieInclusion Y = Z) (x : μ.module.Space) :
    μ.module.lieAction Y x = (hm.1.1.1.bottomValue - Q.transferTrace Y) • x := by
  rw [hm.1.1.1.bottomValue_eq Y hy,add_sub_cancel_right]
  obtain ⟨y,rfl⟩ := VoganThetaParabolic.imaginary_of_inclusion (X := γ.gradingGenerator) hy
  exact hm.central_imaginary y (hm.1.1.1.lift_central hy) x

theorem bottom_bound {Y : (L).kAlgebra} {X : R.realKAlgebra}
    (hy : Q.compactLieInclusion Y = R.compactTmul Complex.I X)
    {I J : Type} [Fintype I] [Fintype J] {b : Module.Basis I ℂ (L).kAlgebra}
    {c : Module.Basis J ℂ (L).complexLieAlgebra} {d : I → ℝ} {f : J → ℝ}
    (hb : IsRealAdBasis Y b d) (hc : IsRealAdBasis Y.val c f)
    {x : μ.module.Space} (hx : x ≠ 0) {a : ℂ} (ha : μ.module.lieAction Y x = a • x) :
    (a - γ.leviScalar Q Y.val).re ≤ halfPositiveSum f - 2 * halfPositiveSum d := by
  obtain ⟨y,rfl⟩ := VoganThetaParabolic.imaginary_of_inclusion hy
  obtain ⟨C,hC,hd⟩ := RealReductiveGroup.compact_central_part y
  let W := ι y - ι C
  have hw : W.val ∈ derivedSeries ℂ (L).complexLieAlgebra 1 := by
    change Complex.I ⊗ₜ[ℝ] y.val - Complex.I ⊗ₜ[ℝ] C.val ∈ _
    rw [← TensorProduct.tmul_sub,derivedSeries_baseChange]
    exact Submodule.tmul_mem_baseChange_of_mem Complex.I hd
  have hK : IsRealAdBasis W b d := by
    intro i
    have he : ⁅ι C,b i⁆ = 0 := Subtype.ext (RealReductiveGroup.imaginary_central C hC _)
    unfold W; rw [sub_lie,he,sub_zero]; exact hb i
  have hL : IsRealAdBasis W.val c f := by
    intro i
    change ⁅(ι y).val - (ι C).val,c i⁆ = _
    rw [sub_lie,RealReductiveGroup.imaginary_central C hC,sub_zero]; exact hc i
  have hz : γ.leviScalar Q (ι y).val = γ.leviScalar Q (ι C).val := by
    rw [← sub_eq_zero,← map_sub]; exact leviScalar_derived hm.1.1.1 hw
  apply hm.meetsGradingBound W hw hK hL x Submodule.mem_top hx
  unfold W
  rw [map_sub,LinearMap.sub_apply,ha,hm.central_imaginary C hC,sub_smul,hz]
end VoganCharacterData.IsFineCompactLabel
end Langlands.RealReductive
