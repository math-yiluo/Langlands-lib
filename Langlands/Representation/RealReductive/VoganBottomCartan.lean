import Langlands.Representation.RealReductive.VoganBottomDominance
import Langlands.Representation.RealReductive.CartanPositiveSystemExists

/-! # A compact Cartan and a chamber adapted to the grading direction -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open RealReductiveGroup Filter
open scoped TensorProduct _root_.Topology
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

theorem RealReductiveGroup.exists_inCompactChamber {T : LieSubalgebra ℝ R.lieAlgebra}
    (ht : R.IsCompactCartan T) (D : T) : ∃ U : T, R.IsRegularElement T U ∧
      R.InCompactChamber (R.positiveRootsOf T U) D := by
  let roots := {α : T →ₗ[ℝ] ℂ | R.IsCartanRoot T α}
  have hf : roots.Finite := finite_cartanRoots ht.1
  have : Finite roots := hf.to_subtype
  have hr : ∃ Y : T, ∀ α : roots, α.val Y ≠ 0 := by
    by_contra! h
    have hcover : ⋃ α : roots, (LinearMap.ker α.val : Set T) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro Y
      obtain ⟨α,hα⟩ := h Y
      exact Set.mem_iUnion.mpr ⟨α,hα⟩
    obtain ⟨α,hα⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcover
    exact α.property.1 (LinearMap.ker_eq_top.mp hα)
  obtain ⟨Y,hY⟩ := hr
  let U (s : ℝ) := D + s • Y
  have h0 : U 0 = D := by simp [U]
  have hs : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ α ∈ roots, α (U s) ≠ 0 ∧
      (0 < (α (U s)).im → 0 ≤ (α D).im) := by
    refine hf.eventually_all.mpr ?_
    intro α hα
    have hc : Continuous fun s => α (U s) := by simp only [U,map_add,map_smul]; fun_prop
    by_cases he : α D = 0
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hp : 0 < s := hs
      simp [U,he,hp.ne',hY ⟨α,hα⟩]
    apply Eventually.filter_mono nhdsWithin_le_nhds
    have hn := hc.continuousAt.eventually_ne (show α (U 0) ≠ 0 by rwa [h0])
    rcases le_or_gt 0 (α D).im with h|h
    · exact hn.mono fun _ h' => ⟨h',fun _ => h⟩
    filter_upwards [hn,(Complex.continuous_im.comp hc).continuousAt.eventually
      (gt_mem_nhds (show (α (U 0)).im < 0 by rwa [h0]))] with s hn hs
    exact ⟨hn,fun hp => (hp.asymm hs).elim⟩
  obtain ⟨s,h⟩ := hs.exists
  exact ⟨U s,fun α ha => (h α ha).1,fun α ha => (h α ha.2.1).2 ha.1.2⟩

namespace VoganCharacterData
local notation "C" => R.compactModel

/-- Cartan and chamber of the connected compact model containing the grading direction. -/
structure BottomCartan (γ : VoganCharacterData R) where
  T : LieSubalgebra ℝ (C).lieAlgebra
  ht : (C).IsCompactCartan T
  D : T
  hz : R.compactTmul (-Complex.I) (R.compactModelReal D) = γ.compactGradingPoint
  U : T
  regular : (C).IsRegularElement T U
  chamber : (C).InCompactChamber ((C).positiveRootsOf T U) D

theorem exists_bottomCartan (γ : VoganCharacterData R) : Nonempty γ.BottomCartan := by
  obtain ⟨T,ht,hT⟩ := R.exists_compactModel_cartan (-γ.gradingGenerator)
  let D : T := ⟨_,hT⟩
  obtain ⟨U,hU,hD⟩ := exists_inCompactChamber ht D
  refine ⟨T,ht,D,?_,U,hU,hD⟩
  change R.compactTmul (-Complex.I) (R.compactModelReal (R.compactModelReal.symm _)) = _
  rw [LieEquiv.apply_symm_apply]
  apply Subtype.ext
  change (-Complex.I) ⊗ₜ[ℝ] (-γ.gradingGenerator.val) = Complex.I ⊗ₜ[ℝ] γ.gradingGenerator.val
  rw [TensorProduct.neg_tmul,TensorProduct.tmul_neg,neg_neg]

namespace BottomCartan
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} (B : γ.BottomCartan)
  (h : Q.HasRootGeometry γ.cartan γ.weight)
local notation "L" => Q.levi.group

def positives := (C).positiveRootsOf B.T B.U

theorem hd : (C).IsPositiveSystem B.T B.positives := ⟨B.U,B.regular,rfl⟩

theorem commutes (Y : B.T) (z : ℂ) :
    ⁅γ.compactGradingPoint,R.compactTmul z (R.compactModelReal Y)⁆ = 0 := by
  rw [← B.hz,← compactModelComplex_tmul,← compactModelComplex_tmul,← LieEquiv.map_lie,
    LieAlgebra.ExtendScalars.bracket_tmul,lie_eq_zero_of_isCartanSubalgebra B.ht.1 B.D.property Y.property,
    TensorProduct.tmul_zero,map_zero]

include h in
theorem exists_lift (Y : B.T) : ∃ X, Q.realCompactInclusion X = R.compactModelReal Y := by
  obtain ⟨W,hw⟩ := h.compactLift (B.commutes Y Complex.I)
  obtain ⟨X,rfl⟩ := VoganThetaParabolic.imaginary_of_inclusion hw
  refine ⟨X,Subtype.ext ?_⟩
  have he : Complex.I ⊗ₜ[ℝ] (Q.realCompactInclusion X).val =
      Complex.I ⊗ₜ[ℝ] (R.compactModelReal Y).val := congrArg Subtype.val hw
  simpa using congrArg (R.complexLieAlgebraCoefficient Complex.imLm) he

/-- The Cartan inclusion into the real compact Lie algebra of the Levi. -/
def lift : B.T →ₗ⁅ℝ⁆ (L).realKAlgebra where
  toFun Y := (B.exists_lift h Y).choose
  map_add' X Y := by
    apply Q.realCompactInclusion_injective
    rw [map_add,(B.exists_lift h _).choose_spec,(B.exists_lift h _).choose_spec,
      (B.exists_lift h _).choose_spec]; exact map_add R.compactModelReal X.val Y.val
  map_smul' c X := by
    apply Q.realCompactInclusion_injective
    rw [map_smul,(B.exists_lift h _).choose_spec,(B.exists_lift h _).choose_spec]
    exact map_smul R.compactModelReal c X.val
  map_lie' {X Y} := by
    apply Q.realCompactInclusion_injective
    rw [LieHom.map_lie,(B.exists_lift h _).choose_spec,(B.exists_lift h _).choose_spec,
      (B.exists_lift h _).choose_spec]; exact LieEquiv.map_lie R.compactModelReal X.val Y.val

theorem lift_eq (Y : B.T) : Q.realCompactInclusion (B.lift h Y) = R.compactModelReal Y :=
  (B.exists_lift h Y).choose_spec

theorem lift_tmul (z : ℂ) (Y : B.T) :
    Q.compactLieInclusion ((L).compactTmul z (B.lift h Y)) = R.compactTmul z (R.compactModelReal Y) := by
  rw [← B.lift_eq h Y]; rfl

end BottomCartan
end VoganCharacterData
end Langlands.RealReductive
