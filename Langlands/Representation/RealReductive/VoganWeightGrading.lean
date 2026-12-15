import Langlands.Representation.RealReductive.VoganCartanTraceDual
import Langlands.Representation.RealReductive.Vogan.ThetaStableData
import Langlands.Representation.RealReductive.CartanConjugateCompact

/-! # The compact grading of a Vogan character -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.RealReductive

open RealReductiveGroup
universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganCartan

variable (C : VoganCartan R)

theorem isClosed_subgroup : IsClosed (C.subgroup : Set G) := by
  let := moduleNormedRing A
  let : T2Space A := inferInstance
  have hc := Units.continuous_val.comp R.isEmbedding.continuous
  have he : (C.subgroup : Set G) =
      ⋂ X : C.lie, {g : G | Commute (R.toUnits g : A) ((X : R.lieAlgebra) : A)} := by
    ext g
    change (∀ X ∈ C.lie, R.adjoint g X = X) ↔ _
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall, R.adjoint_eq_self_iff_commute]
  rw [he]
  exact isClosed_iInter fun _ => isClosed_eq (hc.mul continuous_const) (continuous_const.mul hc)

theorem isCompact_compactSubgroup : IsCompact (C.compactSubgroup : Set G) :=
  R.isCompact_maximalCompact.inter_left C.isClosed_subgroup

private theorem halfSum_eval (p : Module.Dual ℂ C.complexLie → Prop) [DecidablePred p]
    (X : C.complexLie) (f : ℂ →ₗ[ℝ] ℝ) (hp : ∀ α, p α → f (α X) = 0) :
    f (((2 : ℂ)⁻¹ • ∑ᶠ α, if p α then α else 0 : Module.Dual ℂ C.complexLie) X) = 0 := by
  have hh : f ((∑ᶠ α, if p α then α else 0 : Module.Dual ℂ C.complexLie) X) = 0 := by
    refine finsum_induction (fun β : Module.Dual ℂ C.complexLie => f (β X) = 0)
      (by simp) (fun Y Z hY hZ => by simp [hY,hZ]) ?_
    intro α
    split_ifs with h
    · exact hp α h
    · simp
  rw [LinearMap.smul_apply, show (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by simp,
    Complex.coe_smul, map_smul, hh, smul_zero]

theorem compactProjection_of_compact (X : C.compactLie) :
    C.compactProjection (C.ofReal ⟨X,X.2.1⟩) = C.ofReal ⟨X,X.2.1⟩ := by
  apply Subtype.ext
  change (2 : ℂ)⁻¹ • ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra) +
    R.lieCartan.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))) = _
  rw [LinearMap.baseChange_tmul, R.mem_realKAlgebra_iff_lieCartan.mp X.2.2,
    ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  rfl

theorem compactProjection_of_split (X : C.splitLie) :
    C.compactProjection (C.ofReal ⟨X,X.2.1⟩) = 0 := by
  apply Subtype.ext
  change (2 : ℂ)⁻¹ • ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra) +
    R.lieCartan.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))) = 0
  rw [LinearMap.baseChange_tmul, R.mem_pSpace_iff_lieCartan.mp X.2.2,
    TensorProduct.tmul_neg, add_neg_cancel, smul_zero]

end VoganCartan

namespace VoganCharacterData

variable (γ : VoganCharacterData R)

theorem norm_compactCharacter (t : γ.cartan.compactSubgroup) : ‖(γ.compactCharacter t : ℂ)‖ = 1 := by
  let : CompactSpace γ.cartan.compactSubgroup := isCompact_iff_compactSpace.mp γ.cartan.isCompact_compactSubgroup
  exact norm_eq_one_of_compactSpace γ.compactCharacter (γ.continuousCharacter.comp
    (continuous_subtype_val.subtype_mk (fun t : γ.cartan.compactSubgroup => t.2.1))) t

theorem weight_compact_re (X : γ.cartan.compactLie) : (γ.weight (γ.cartan.ofReal ⟨X,X.2.1⟩)).re = 0 := by
  classical
  let Y : γ.cartan.lie := ⟨X,X.2.1⟩
  have hr : (γ.cartan.rhoImaginary γ.weight (γ.cartan.ofReal Y)).re = 0 := by
    unfold VoganCartan.rhoImaginary
    exact γ.cartan.halfSum_eval _ _ Complex.reLm fun _ h => h.1.1.re_eq_zero X
  have hk : (γ.cartan.rhoCompactImaginary γ.weight (γ.cartan.ofReal Y)).re = 0 := by
    unfold VoganCartan.rhoCompactImaginary
    exact γ.cartan.halfSum_eval _ _ Complex.reLm fun _ h => h.1.1.1.re_eq_zero X
  have he := γ.differential Y 1
  simp only [one_smul, Complex.ofReal_one, one_mul] at he
  have hn := γ.norm_compactCharacter (γ.cartan.compactExp X)
  change ‖(γ.character ⟨R.exp (X : R.lieAlgebra),_⟩ : ℂ)‖ = 1 at hn
  rw [he, Complex.norm_exp, Real.exp_eq_one_iff, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, Complex.sub_re, Complex.add_re, hr,
    Complex.mul_re, hk] at hn
  simpa using hn

theorem character_splitExp (X : γ.cartan.splitLie) (s : ℝ) :
    (γ.character ⟨R.exp (s • (X : R.lieAlgebra)), γ.cartan.exp_mem_subgroup
      (γ.cartan.lie.smul_mem s X.2.1)⟩ : ℂ) =
      Complex.exp ((s : ℂ) * γ.weight (γ.cartan.ofReal ⟨X,X.2.1⟩)) := by
  classical
  let Y : γ.cartan.lie := ⟨X,X.2.1⟩
  have hr : γ.cartan.rhoImaginary γ.weight (γ.cartan.ofReal Y) = 0 := by
    unfold VoganCartan.rhoImaginary
    apply Complex.ext
    · exact γ.cartan.halfSum_eval _ _ Complex.reLm fun _ h => by rw [h.1.2 X, map_zero]
    · exact γ.cartan.halfSum_eval _ _ Complex.imLm fun _ h => by rw [h.1.2 X, map_zero]
  have hk : γ.cartan.rhoCompactImaginary γ.weight (γ.cartan.ofReal Y) = 0 := by
    unfold VoganCartan.rhoCompactImaginary
    apply Complex.ext
    · exact γ.cartan.halfSum_eval _ _ Complex.reLm fun _ h => by rw [h.1.1.2 X, map_zero]
    · exact γ.cartan.halfSum_eval _ _ Complex.imLm fun _ h => by rw [h.1.1.2 X, map_zero]
  simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, hr, hk,
    smul_zero, add_zero, sub_zero] using γ.differential Y s

/-- The real compact generator representing the compact restriction of the weight
under the trace pairing after multiplication by `i`. -/
def gradingGenerator : R.realKAlgebra := ⟨γ.cartan.compactDual γ.weight, (γ.cartan.compactDual γ.weight).2.2⟩

/-- The degree of a root in the grading attached to the character. -/
def rootDegree (α : Module.Dual ℂ γ.cartan.complexLie) : ℝ :=
  -(α (γ.cartan.ofReal ⟨γ.cartan.compactDual γ.weight, (γ.cartan.compactDual γ.weight).2.1⟩)).im

theorem compactWeight_rootDual (α : Module.Dual ℂ γ.cartan.complexLie) :
    γ.cartan.compactWeight γ.weight (γ.cartan.rootDual α) = (γ.rootDegree α : ℂ) := by
  have he : (γ.weight (γ.cartan.ofReal ⟨γ.cartan.compactDual α, (γ.cartan.compactDual α).2.1⟩)).im =
      (α (γ.cartan.ofReal ⟨γ.cartan.compactDual γ.weight, (γ.cartan.compactDual γ.weight).2.1⟩)).im := by
    rw [← γ.cartan.trace_compactDual γ.weight, ← γ.cartan.trace_compactDual α, R.lieAlgebraTraceForm_symmetric]
  rw [VoganCartan.compactWeight, LinearMap.comp_apply, VoganCartan.rootDual,
    map_add, γ.cartan.compactProjection_of_split, map_smul, γ.cartan.compactProjection_of_compact,
    zero_add, map_smul, smul_eq_mul]
  apply Complex.ext
  · rw [Complex.I_mul_re, he, Complex.ofReal_re]; rfl
  · rw [Complex.I_mul_im, γ.weight_compact_re, Complex.ofReal_im]

theorem compactWeight_coroot {α : Module.Dual ℂ γ.cartan.complexLie} (h : γ.cartan.IsRoot α)
    {X : γ.cartan.complexLie} (hX : γ.cartan.IsCoroot α X) :
    ∃ c : ℝ, 0 < c ∧ γ.cartan.compactWeight γ.weight X = ((c * γ.rootDegree α : ℝ) : ℂ) := by
  obtain ⟨c,hc,rfl⟩ := h.coroot_pos_smul hX
  exact ⟨c,hc,by rw [map_smul, γ.compactWeight_rootDual, smul_eq_mul, Complex.ofReal_mul]⟩

end VoganCharacterData
end Langlands.RealReductive
