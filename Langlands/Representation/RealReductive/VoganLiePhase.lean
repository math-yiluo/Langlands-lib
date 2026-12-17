import Langlands.Representation.RealReductive.VoganPhaseNormalizer
import Langlands.Representation.RealReductive.RealCartanInverseCayley

/-! # Split phases on the ambient and compact Lie algebras -/

noncomputable section
set_option autoImplicit false
open scoped Real TensorProduct
namespace Langlands.RealReductive.ParabolicPair.IntegralDirection
open private expAd_apply_of_lie_eq_smul from Langlands.Representation.RealReductive.NoncompactCartanRootCayley
open private VoganCompactType.span_compactTmul from Langlands.Representation.RealReductive.VoganCompactQuotients
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {P : ParabolicPair R} (H : P.IntegralDirection) {α : Module.Dual ℝ P.splitPart}
local notation "L" => R.complexLieAlgebra
local notation "K" => R.kAlgebra

/-- The adjoint action of the phase of an integral split direction. -/
def lieTwist : L ≃ₗ⁅ℂ⁆ L :=
  R.complexExpAdjoint (((π : ℂ) * Complex.I) ⊗ₜ[ℝ] P.splitLieInclusion H.point)

theorem lieTwist_root {X : R.lieAlgebra} (hx : (X : A) ∈ P.rootSpace α)
    (n : ℤ) (he : α H.point = (n : ℝ)) :
    H.lieTwist ((1 : ℂ) ⊗ₜ[ℝ] X) = (-1 : ℂ)^n • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
  have hl : ⁅P.splitLieInclusion H.point,X⁆ = α H.point • X :=
    Subtype.ext ((P.mem_rootSpace.mp hx).2 H.point)
  have hb : ⁅((π : ℂ) * Complex.I) ⊗ₜ[ℝ] P.splitLieInclusion H.point,(1 : ℂ) ⊗ₜ[ℝ] X⁆ =
      ((n : ℂ) * ((π : ℂ) * Complex.I)) • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
    rw [LieAlgebra.ExtendScalars.bracket_tmul,mul_one,hl,he,← TensorProduct.smul_tmul,
      Complex.real_smul,Complex.ofReal_intCast,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [lieTwist,R.complexExpAdjoint_apply,expAd_apply_of_lie_eq_smul hb,Complex.exp_int_mul,
    Complex.exp_pi_mul_I]

theorem lieTwist_zeroWeight {X : R.realKAlgebra} (hx : ((X : R.lieAlgebra) : A) ∈ P.rootSpace 0) :
    H.lieTwist (R.compactTmul 1 X) = (R.compactTmul 1 X : K).val := by
  have he := H.lieTwist_root (X := X.val) hx 0 (by simp)
  rw [zpow_zero,one_smul] at he
  exact he

theorem lieTwist_generator (D : VoganRealRootTriple P α) (n : ℤ) (he : α H.point = (n : ℝ)) :
    H.lieTwist (R.compactTmul 1 D.compactGenerator) =
      (-1 : ℂ)^n • (R.compactTmul 1 D.compactGenerator).val := by
  have hp := H.lieTwist_root (X := D.positive) D.positive_mem n he
  have hn := H.lieTwist_root (X := R.lieCartan D.positive)
    (CoefficientShift.lieCartan_mem_rootSpace P D.positive_mem) (-n) (by simp [he])
  rw [zpow_neg,← inv_zpow,inv_neg,inv_one] at hn
  change H.lieTwist ((1 : ℂ) ⊗ₜ[ℝ] (D.positive + R.lieCartan D.positive)) =
    (-1 : ℂ)^n • ((1 : ℂ) ⊗ₜ[ℝ] (D.positive + R.lieCartan D.positive))
  rw [TensorProduct.tmul_add,map_add,hp,hn,smul_add]

private theorem lieTwist_real_mem (hp : P.IsMinimal) (X : R.realKAlgebra) :
    H.lieTwist (R.compactTmul 1 X) ∈ K := by
  have hr (Y : R.realKAlgebra) (hy : Y ∈ P.reducedGenerators) :
      H.lieTwist (R.compactTmul 1 Y) ∈ K := by
    obtain ⟨α,ha,D,rfl⟩ := hy
    obtain ⟨n,hn⟩ := H.integral ha.1
    rw [H.lieTwist_generator D n hn]
    exact (K).smul_mem _ (R.compactTmul 1 D.compactGenerator).property
  have hs : X ∈ Submodule.span ℝ P.compactGenerators := by rw [P.span_compactGenerators hp]; trivial
  induction hs using Submodule.span_induction with
  | mem Y hY =>
    rcases hY with hz|hy|⟨U,hu,V,hv,rfl⟩
    · rw [H.lieTwist_zeroWeight hz]; exact (R.compactTmul 1 Y).property
    · exact hr Y hy
    · have he : (R.compactTmul 1 ⁅U,V⁆).val = ⁅(R.compactTmul 1 U).val,(R.compactTmul 1 V).val⁆ := by
        change (1 : ℂ) ⊗ₜ[ℝ] ⁅U.val,V.val⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] U.val,(1 : ℂ) ⊗ₜ[ℝ] V.val⁆
        rw [LieAlgebra.ExtendScalars.bracket_tmul,one_mul]
      rw [he,LieEquiv.map_lie]
      exact (K).lie_mem (hr _ hu) (hr _ hv)
  | zero =>
    change H.lieTwist ((1 : ℂ) ⊗ₜ[ℝ] (0 : R.lieAlgebra)) ∈ K
    rw [TensorProduct.tmul_zero,map_zero]; exact (K).zero_mem
  | add U V _ _ hu hv =>
    change H.lieTwist ((1 : ℂ) ⊗ₜ[ℝ] (U.val + V.val)) ∈ K
    rw [TensorProduct.tmul_add,map_add]; exact (K).add_mem hu hv
  | smul a U _ hu =>
    have he : (R.compactTmul 1 (a • U)).val = (a : ℂ) • (R.compactTmul 1 U).val := by
      change (1 : ℂ) ⊗ₜ[ℝ] (a • U.val) = (a : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] U.val)
      rw [Complex.coe_smul,TensorProduct.tmul_smul]; rfl
    rw [he,map_smul]; exact (K).smul_mem _ hu

theorem lieTwist_mem (hp : P.IsMinimal) (X : K) : H.lieTwist X.val ∈ K := by
  have hs : X ∈ Submodule.span ℂ (Set.range (R.compactTmul 1)) := by
    rw [VoganCompactType.span_compactTmul]; trivial
  induction hs using Submodule.span_induction with
  | mem Y hY => obtain ⟨U,rfl⟩ := hY; exact H.lieTwist_real_mem hp U
  | zero => exact (show H.lieTwist (0 : L) ∈ K by rw [map_zero]; exact (K).zero_mem)
  | add U V _ _ hu hv =>
    change H.lieTwist (U.val + V.val) ∈ K
    rw [map_add]; exact (K).add_mem hu hv
  | smul a U _ hu =>
    change H.lieTwist (a • U.val) ∈ K
    rw [map_smul]; exact (K).smul_mem _ hu

/-- Restriction of split phase conjugation to the complexified compact algebra. -/
def compactLieTwist (hp : P.IsMinimal) : K ≃ₗ⁅ℂ⁆ K := by
  let f : K →ₗ⁅ℂ⁆ K :=
    { toFun := fun X => ⟨H.lieTwist X.val,H.lieTwist_mem hp X⟩
      map_add' := fun _ _ => Subtype.ext (map_add H.lieTwist _ _)
      map_smul' := fun a X => Subtype.ext (map_smul H.lieTwist a X.val)
      map_lie' := fun {_ _} => Subtype.ext (LieEquiv.map_lie H.lieTwist _ _) }
  have hi : Function.Injective f := fun _ _ he =>
    Subtype.ext (H.lieTwist.injective (congrArg Subtype.val he))
  exact LieEquiv.ofBijective f ⟨hi,LinearMap.surjective_of_injective hi⟩

theorem compactLieTwist_val (hp : P.IsMinimal) (X : K) :
    (H.compactLieTwist hp X).val = H.lieTwist X.val := rfl

end Langlands.RealReductive.ParabolicPair.IntegralDirection
