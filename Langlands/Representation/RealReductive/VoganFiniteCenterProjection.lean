import Langlands.Representation.RealReductive.VoganIntegralGrading
import Langlands.Representation.RealReductive.VoganNilCenterCharacter
import Langlands.Representation.RealReductive.ParabolicInductionParameters
import Langlands.Algebra.ParabolicCenterProjectionFiniteProof

/-! # Finiteness of the center projection for a theta-stable parabolic -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean.HarishChandraPair ModuleRep ModuleCochainComplex
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Algebra.ParabolicCenterProjection
open private compactAdjointEigenspace from
  Langlands.Representation.RealReductive.Vogan.ThetaParabolic
open private span_positive_of_adjoint_eigenbasis compactAdjointEigen_iff from
  Langlands.Representation.RealReductive.Vogan.ThetaParabolicCenterProjection
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)
local notation "L" => R.complexLieAlgebra
local notation "ZG" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra)
local notation "ZL" => Subalgebra.center ℂ
  (UniversalEnvelopingAlgebra ℂ Q.levi.group.complexLieAlgebra)

/-- An integral adjoint grading with the given Levi and the right ideal inclusion
needed to transfer the nilradical congruence. -/
def IsIntegralCenterGrading (H : L) : Prop :=
  Submodule.span ℂ {Y : L | ∃ k : ℤ, ⁅H,Y⁆ = (k : ℂ) • Y} = ⊤ ∧
  (∀ Y : L, Y ∈ Set.range Q.levi.complexInclusion ↔ ⁅H,Y⁆ = 0) ∧
  generatorRightIdeal Q.ambientNilradical ≤ positiveRightIdeal H

set_option maxHeartbeats 800000 in
theorem exists_integralCenterGrading : ∃ H, Q.IsIntegralCenterGrading H := by
  obtain ⟨b₀,d₀,hb⟩ := RealGrading.simultaneous_basis
    (fun _ : Unit => LieAlgebra.ad ℂ (L) Q.gradingElement)
    (fun _ _ _ => Commute.refl _) (fun _ => Q.grading_span)
  let b := b₀.reindex (Equiv.ulift.{u}).symm
  let d := fun i : ULift.{u} (Fin (Module.finrank ℂ (L))) => d₀ () i.down
  have he : ∀ i, ⁅Q.gradingElement,b i⁆ = (d i : ℂ) • b i := by
    intro i
    rw [show b i = b₀ i.down from Module.Basis.reindex_apply ..]
    exact hb () i.down
  have he' : ∀ i, b i ∈ compactAdjointEigenspace R Q.compactGrading.choose (d i) :=
    fun i => (compactAdjointEigen_iff Q.compactGrading.choose (d i) (b i)).mpr (he i)
  obtain ⟨H,hker,hint⟩ := RealGrading.exists_integral_adjoint
    R.isPositiveAdjointForm_lieAlgebraDaggerTraceForm (T := Q.gradingElement) (b := b) (d := d) he
  refine ⟨H,?_,?_,?_⟩
  · apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    obtain ⟨k,hk,_⟩ := hint i
    exact ⟨k,hk⟩
  · intro Y
    change Y ∈ LinearMap.range Q.levi.complexInclusion.toLinearMap ↔ _
    rw [Q.grading_zero,LinearMap.mem_ker]
    exact hker Y
  · have hnil : Q.ambientNilradical = Submodule.span ℂ (b '' {i | 0 < d i}) :=
      Q.compactGrading.choose_spec.2.2.trans
        (span_positive_of_adjoint_eigenbasis Q.compactGrading.choose b d he').symm
    rw [hnil,generatorRightIdeal_span_image]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,a,rfl⟩
    obtain ⟨k,hk,hs⟩ := hint i
    have hpos := hs.mp hi
    have hcast : (k : ℂ) = ((k.toNat - 1 + 1 : ℕ) : ℂ) := by
      exact_mod_cast (show k = ((k.toNat - 1 + 1 : ℕ) : ℤ) by omega)
    rw [hcast] at hk
    exact Submodule.subset_span ⟨_,b i,hk,a,rfl⟩

theorem finite_of_projectsCenter (p : ZG →ₐ[ℂ] ZL) (hp : Q.ProjectsCenter p) : p.Finite := by
  obtain ⟨H,hspan,hrange,hle⟩ := Q.exists_integralCenterGrading
  have := R.hasCentralRadical_complexLieAlgebra
  exact parabolicCenterProjectionFinite (L) _ Q.levi.complexInclusion H
    LieAlgebra.HasCentralRadical.radical_eq_center hspan Q.leviInclusion_injective hrange p
    (fun z => hle (hp z))

variable (X : ModuleRep.{v,u,max u w} R.harishChandraPair)
  (hR : R.IsInnerType) (ψ : R.envelopingCenter →ₐ[ℂ] ℂ)
  (hX : HasSpecifiedInfinitesimalCharacter R X.lieAction ψ)
include hR hX

theorem finite_nilHomology_center_of_character (m : ℕ) :
    FiniteDimensional ℂ (Q.leviCenterAction (Q.nilHomology X m)).range := by
  obtain ⟨p,hp⟩ := thetaParabolicCenterProjection A G R Q
  exact Q.finite_nilHomology_center p hp X hR ψ hX (Q.finite_of_projectsCenter p hp) m

variable {n : ℕ} {Y : ModuleRep.{v,u,z} R.harishChandraPair}
  {W : ModuleRep.{v,u,max u w} Q.levi.group.harishChandraPair}
  {I : ModuleCochainComplex.{v,u,max u w} Q.parabolicPair}
  {J : ModuleCochainComplex.{v,u,max u w} R.harishChandraPair}

/-- A nonzero map to the first derived value forces the twisted input character
on lower homology or a nonzero map from homology in that degree. -/
theorem first_nilHomology_alternative (hi : I.IsInjectiveResolution (Q.standardInput W))
    (hj : I.IsRightAdjointComplex Q.standardMap J) (hy : J.IsCohomology n Y)
    (he : ∀ m < n, J.IsExactAt m) (f : X.arrows Y) (hf : f ≠ 0)
    (χ : Q.levi.group.envelopingCenter →ₐ[ℂ] ℂ)
    (hχ : HasSpecifiedInfinitesimalCharacter Q.levi.group
      ((Q.standardInput W).lieAction.comp Q.leviToLie) χ) :
    (∃ m < n, ∃ x : (Q.nilHomology X m).Space, x ≠ 0 ∧
      ∀ a, Q.leviCenterAction (Q.nilHomology X m) a x = χ a • x) ∨
    ∃ g : (Q.nilHomology X n).arrows (Q.standardInput W), g ≠ 0 := by
  refine or_iff_not_imp_left.mpr fun h =>
    Q.first_nilHomology_of_no_eigenvector X hR hi hj hy he f hf χ hχ
      (fun m _ => Q.finite_nilHomology_center_of_character X hR ψ hX m) ?_
  exact fun m hm hx => h ⟨m,hm,hx⟩

end Langlands.RealReductive.VoganThetaParabolic
