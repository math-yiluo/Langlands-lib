import Langlands.Representation.RealReductive.VoganLoweringHull
import Langlands.Representation.RealReductive.VoganGradingDirection

/-! # A top eigenspace criterion for compact types -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open VoganLieResolution Langlands.Algebra.IsPositiveAdjointForm
open scoped TensorProduct
open private VoganLieResolution.eigen_real from
  Langlands.Representation.RealReductive.VoganGradingDirection
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
local notation "ι" => R.compactTmul Complex.I
local notation "Ad" => R.compactPair.ad

namespace VoganLieResolution
/-- Simultaneous real adjoint eigenbases in both Lie algebras. -/
theorem joint_compact_bases (D X : R.realKAlgebra) (hc : ⁅ι X,ι D⁆ = 0) :
    ∃ (n m : ℕ) (b : Module.Basis (Fin n) ℂ R.kAlgebra)
      (c : Module.Basis (Fin n ⊕ Fin m) ℂ R.complexLieAlgebra)
      (d f : Fin n → ℝ) (e g : Fin n ⊕ Fin m → ℝ),
      IsRealAdBasis (ι D) b d ∧ IsRealAdBasis (ι X) b f ∧
      IsRealAdBasis (ι D).val c e ∧ IsRealAdBasis (ι X).val c g := by
  have hl : ⁅X,D⁆ = 0 := by
    have he : ⁅Complex.I ⊗ₜ[ℝ] X.val,Complex.I ⊗ₜ[ℝ] D.val⁆ = (0 : R.complexLieAlgebra) :=
      congrArg Subtype.val hc
    rw [LieAlgebra.ExtendScalars.bracket_tmul,Complex.I_mul_I] at he
    apply Subtype.ext
    change ⁅X.val,D.val⁆ = 0
    simpa only [reTensor_tmul,map_zero,Complex.neg_re,Complex.one_re,neg_one_smul,neg_eq_zero]
      using congrArg (reTensor R.lieAlgebra) he
  obtain ⟨F,hF⟩ := exists_compactFlag R {D,X} (by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro _ (rfl|rfl) _ (rfl|rfl) <;> first | exact lie_self _ | exact hl | rw [← lie_skew,hl,neg_zero])
  obtain ⟨S⟩ := F.exists_symmetricWeightBasis
  have ht (Y : R.realKAlgebra) (hy : Y ∈ ({D,X} : Set R.realKAlgebra)) :
      ∃ a b, IsRealAdBasis (ι Y) F.basis.b a ∧ IsRealAdBasis (ι Y).val S.b b := by
    let t : F.H := ⟨_,hF Y hy Complex.I⟩
    have hr (i) : (S.weight i t).im = 0 := VoganLieResolution.eigen_real (imaginaryCompact_selfAdjoint Y)
      (S.b.ne_zero i) (S.eigen t i)
    refine ⟨fun i => (F.basis.w i t).re,_,?_,S.realAdBasis t hr⟩
    intro i
    have hi : (F.basis.w i t).im = 0 := hr (.inl i)
    rw [show ((F.basis.w i t).re : ℂ) = F.basis.w i t from Complex.ext rfl hi.symm]
    exact (LieModule.mem_weightSpace _ _).mp (F.basis.mem i) t
  obtain ⟨d,e,hd,he⟩ := ht D (by simp)
  obtain ⟨f,g,hf,hg⟩ := ht X (by simp)
  exact ⟨_,_,_,_,_,_,_,_,hd,hf,he,hg⟩
end VoganLieResolution

namespace VoganCompactType
variable (τ : VoganCompactType.{u,v,w} R)
local notation "ρ" => τ.module.groupAction
local notation "π" => τ.module.lieAction

/-- Conditions at a nonzero subspace that detect a complete top eigenspace,
including the effect of disconnected compact translates. -/
structure TopConditions (D : R.realKAlgebra) (z : ℂ) (U : Submodule ℂ τ.module.Space) : Prop where
  nonzero : U ≠ ⊥
  eigen : U ≤ (π (ι D)).eigenspace z
  stable : ∀ (Y : R.kAlgebra) (r : ℝ), 0 ≤ r → ⁅ι D,Y⁆ = (r : ℂ) • Y → ∀ x ∈ U, π Y x ∈ U
  fixed : ∀ k, Ad k (ι D) = ι D → ∀ x ∈ U, ρ k⁻¹ x ∈ U
  strict : ∀ k, Aligned (ι D) (Ad k (ι D)) → Ad k (ι D) ≠ ι D →
    U ≤ lowerSpectrum (π (Ad k (ι D))) z.re

variable {τ} {D : R.realKAlgebra} {z : ℂ} {U : Submodule ℂ τ.module.Space}

theorem TopConditions.eigenspace_eq (h : τ.TopConditions D z U) :
    (π (ι D)).eigenspace z = U := by
  apply τ.eigenspace_eq_of_aligned D z (W := actionHull (π) U Set.univ)
    (ne_bot_of_le_ne_bot h.nonzero le_actionHull)
    (fun Y _ hx => actionHull_action (Set.mem_univ Y) hx) h.eigen _ h.fixed
  · intro k ha hn
    let X : R.realKAlgebra := ⟨R.maximalCompactAdjoint k D.val,
      R.maximalCompactAdjoint_mem_realKAlgebra k D.property⟩
    obtain ⟨_,_,_,_,_,_,_,_,hd,hf,_,_⟩ := joint_compact_bases D X ha.commute
    exact ha.hull_le hd hf (fun i hr => h.stable _ _ hr (hd i)) (h.strict k ha hn)
  · obtain ⟨_,_,_,_,_,_,_,_,hd,_,_,_⟩ := joint_compact_bases D D (lie_self _)
    exact hd.hull_le h.eigen fun i hr => h.stable _ _ hr (hd i)

end VoganCompactType
end Langlands.RealReductive
