import Langlands.Representation.RealReductive.VoganRootGeometry
import Langlands.Representation.RealReductive.CompactCartanRhoDominance

/-! # Root basis and trace on the Vogan nilradical -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.RealReductive.VoganCharacterData

open RealReductiveGroup
universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (γ : VoganCharacterData R)

local notation "W" => Module.Dual ℂ γ.cartan.complexLie
local notation "U" => γ.thetaParabolic.ambientNilradical

/-- The positive grading roots. -/
def nilRoots : Finset (W) :=
  (show Set.Finite {α | γ.cartan.IsParabolicRoot γ.weight α} from
    γ.finiteRoots.subset fun _ h => h.1).toFinset

theorem mem_nilRoots {α : W} : α ∈ γ.nilRoots ↔ γ.cartan.IsParabolicRoot γ.weight α :=
  Set.Finite.mem_toFinset _

theorem rootSpace_le_nilradical (α : γ.nilRoots) : γ.cartan.rootSpace α ≤ U := by
  rw [γ.thetaParabolic_hasRootGeometry.2.2.2]
  exact le_iSup_of_le α.val (le_iSup_of_le (γ.mem_nilRoots.mp α.property) le_rfl)

/-- Choose one nonzero root vector for each positive grading root. -/
theorem exists_nilBasis : ∃ b : Module.Basis γ.nilRoots ℂ (U),
    ∀ α : γ.nilRoots, (b α : R.complexLieAlgebra) ∈ γ.cartan.rootSpace α := by
  classical
  have hr (α : γ.nilRoots) := (γ.mem_nilRoots.mp α.property).1
  choose v hv hn using fun α : γ.nilRoots => Submodule.exists_mem_ne_zero_of_ne_bot (hr α).2
  have hind : iSupIndep (fun α : γ.nilRoots => γ.cartan.rootSpace α) := by
    simp_rw [γ.cartan.rootSpace_eq]
    exact (R.iSupIndep_cartanRootSpace γ.cartan.thetaStable.1).comp
      (γ.cartan.restrictWeight_bijective.1.comp Subtype.val_injective)
  have hlin : LinearIndependent ℂ v := hind.linearIndependent _ hv hn
  have he : Submodule.span ℂ (Set.range v) = U := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨α,rfl⟩
      exact γ.rootSpace_le_nilradical α (hv α)
    rw [γ.thetaParabolic_hasRootGeometry.2.2.2]
    refine iSup_le fun α => iSup_le fun hα x hx => ?_
    let i : γ.nilRoots := ⟨α,γ.mem_nilRoots.mpr hα⟩
    let w : γ.cartan.rootSpace α := ⟨v i,hv i⟩
    have hw : w ≠ 0 := fun he => hn i (congrArg Subtype.val he)
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' w hw).mp hα.1.finrank_eq_one ⟨x,hx⟩
    have hc : c • v i = x := congrArg Subtype.val hc
    rw [← hc]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self i))
  refine ⟨(Module.Basis.span hlin).map (LinearEquiv.ofEq _ _ he), fun α => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.span_apply]
  exact hv α

/-- A half-sum over a subset of the nilradical roots, evaluated on the Cartan. -/
theorem nil_halfSum (p : W → Prop) [DecidablePred p]
    (hp : ∀ α, p α → γ.cartan.IsParabolicRoot γ.weight α) (X : γ.cartan.complexLie) :
    ((2 : ℂ)⁻¹ • ∑ᶠ α, if p α then α else 0 : W) X =
      (2 : ℂ)⁻¹ * ∑ α : γ.nilRoots, if p α then α.val X else 0 := by
  classical
  have hs : Function.support (fun α : W => if p α then α else 0) ⊆ ↑γ.nilRoots := by
    intro α h
    exact γ.mem_nilRoots.mpr (hp α (by by_contra hh; exact h (ite_eq_right hh)))
  rw [LinearMap.smul_apply, smul_eq_mul, finsum_eq_sum_of_support_subset _ hs,
    ← Finset.sum_attach, LinearMap.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun α _ => by split_ifs <;> rfl

theorem rhoParabolic_apply (X : γ.cartan.complexLie) :
    γ.cartan.rhoParabolic γ.weight X = (2 : ℂ)⁻¹ * ∑ α : γ.nilRoots, α.val X := by
  classical
  unfold VoganCartan.rhoParabolic
  rw [γ.nil_halfSum _ (fun _ h => h)]
  congr 1
  exact Finset.sum_congr rfl fun α _ => ite_eq_left (γ.mem_nilRoots.mp α.property)

/-- The adjoint action of a Cartan element on the nilradical has trace twice `ρ(𝔲)`. -/
theorem trace_nilradical (X : γ.cartan.complexLie) (f : Module.End ℂ (U))
    (hf : ∀ Y : U, (f Y : R.complexLieAlgebra) = ⁅(X : R.complexLieAlgebra), (Y : R.complexLieAlgebra)⁆) :
    LinearMap.trace ℂ (U) f = 2 * γ.cartan.rhoParabolic γ.weight X := by
  classical
  obtain ⟨b,hb⟩ := γ.exists_nilBasis
  rw [γ.rhoParabolic_apply, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul,
    LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun α _ => ?_
  have he : f (b α) = α.val X • b α := Subtype.ext ((hf _).trans (hb α X))
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply, he]

end Langlands.RealReductive.VoganCharacterData
