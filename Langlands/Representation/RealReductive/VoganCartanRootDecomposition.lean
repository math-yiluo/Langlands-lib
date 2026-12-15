import Langlands.Representation.RealReductive.Vogan.CharacterData
import Langlands.Representation.RealReductive.CartanRootDecomposition
import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem

/-! # Root decomposition in complex Cartan coordinates -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.RealReductive.VoganCartan

open RealReductiveGroup
universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G} (C : VoganCartan R)

/-- The real Cartan inclusion into the complex span. -/
def ofRealLinear : C.lie →ₗ[ℝ] C.complexLie :=
  ((TensorProduct.mk ℝ ℂ R.lieAlgebra 1).comp C.lie.toSubmodule.subtype).codRestrict
    (C.complexLie.restrictScalars ℝ) (fun X => (C.ofReal X).property)

/-- Restrict a complex Cartan weight to the real Cartan. -/
def restrictWeight (α : Module.Dual ℂ C.complexLie) : C.lie →ₗ[ℝ] ℂ :=
  (α.restrictScalars ℝ).comp C.ofRealLinear

theorem complexLie_induction {p : C.complexLie → Prop}
    (mem : ∀ X : C.lie, p (C.ofReal X)) (zero : p 0)
    (add : ∀ X Y, p X → p Y → p (X + Y)) (smul : ∀ (c : ℂ) X, p X → p (c • X))
    (X : C.complexLie) : p X := by
  obtain ⟨X,hX⟩ := X
  change X ∈ Submodule.span ℂ _ at hX
  induction hX using Submodule.span_induction with
  | mem x hx => obtain ⟨Y, hy, rfl⟩ := hx; exact mem ⟨Y, hy⟩
  | zero => exact zero
  | add x y hx hy h₁ h₂ => exact add ⟨x,hx⟩ ⟨y,hy⟩ h₁ h₂
  | smul c x hx h => exact smul c ⟨x,hx⟩ h

theorem restrictWeight_bijective : Function.Bijective C.restrictWeight := by
  constructor
  · intro α β h
    apply LinearMap.ext
    refine C.complexLie_induction (p := fun X => α X = β X) ?_ ?_ ?_ ?_
    · exact fun X => LinearMap.congr_fun h X
    · simp
    · intro X Y hX hY; rw [map_add, map_add, hX, hY]
    · intro c X hX; rw [map_smul, map_smul, hX]
  · intro α
    obtain ⟨f,hf⟩ := α.exists_extend (p := C.lie.toSubmodule)
    refine ⟨(f.liftBaseChange ℂ).comp C.complexLie.subtype, LinearMap.ext fun X => ?_⟩
    change f.liftBaseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) = _
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    exact LinearMap.congr_fun hf X

theorem rootSpace_eq (α : Module.Dual ℂ C.complexLie) :
    C.rootSpace α = R.cartanRootSpace C.lie (C.restrictWeight α) := by
  ext X
  rw [R.mem_cartanRootSpace]
  constructor
  · exact fun h Y => h (C.ofReal Y)
  · intro h
    change ∀ Y : C.complexLie, ⁅(Y : R.complexLieAlgebra), X⁆ = α Y • X
    refine C.complexLie_induction (p := fun Y => ⁅(Y : R.complexLieAlgebra), X⁆ = α Y • X) ?_ ?_ ?_ ?_
    · exact h
    · simp
    · intro Y Z hY hZ
      rw [Submodule.coe_add, add_lie, hY, hZ, map_add, add_smul]
    · intro c Y hY
      rw [Submodule.coe_smul_of_tower, smul_lie (R := ℂ) c (Y : R.complexLieAlgebra) X, hY, map_smul, smul_assoc]

theorem isRoot_iff (α : Module.Dual ℂ C.complexLie) :
    C.IsRoot α ↔ R.IsCartanRoot C.lie (C.restrictWeight α) := by
  have h : C.restrictWeight 0 = 0 := rfl
  rw [IsRoot, IsCartanRoot, C.rootSpace_eq, ← h, C.restrictWeight_bijective.1.ne_iff]

theorem rootSpace_zero : C.rootSpace 0 = C.complexLie := by
  rw [C.rootSpace_eq, show C.restrictWeight 0 = 0 from rfl]
  apply le_antisymm
  · intro X hX
    obtain ⟨U,V,rfl⟩ := R.exists_cartan_parts_of_mem_zeroRootSpace C.thetaStable.1 hX
    apply C.complexLie.add_mem (C.ofReal U).property
    simpa only [ofReal, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
      C.complexLie.smul_mem Complex.I (C.ofReal V).property
  · apply Submodule.span_le.mpr
    rintro _ ⟨Y,hY,rfl⟩
    have := R.isLieAbelian_of_isCartanSubalgebra C.thetaStable.1
    rw [SetLike.mem_coe, R.mem_cartanRootSpace]
    intro Z
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra), (1 : ℂ) ⊗ₜ[ℝ] ((⟨Y,hY⟩ : C.lie) : R.lieAlgebra)⁆ = _
    rw [LieAlgebra.ExtendScalars.bracket_tmul, ← LieSubalgebra.coe_bracket,
      trivial_lie_zero C.lie C.lie Z]
    simp

theorem iSup_rootSpace_eq_top : (⨆ α, C.rootSpace α) = ⊤ := by
  rw [eq_top_iff, ← R.iSup_cartanRootSpace_eq_top C.thetaStable.1]
  refine iSup_le fun α => ?_
  obtain ⟨β, rfl⟩ := C.restrictWeight_bijective.2 α
  rw [← C.rootSpace_eq]
  exact le_iSup _ β

variable {C} {α : Module.Dual ℂ C.complexLie}

theorem IsRoot.finrank_eq_one (h : C.IsRoot α) : Module.finrank ℂ (C.rootSpace α) = 1 := by
  rw [C.rootSpace_eq]
  exact R.finrank_cartanRootSpace_eq_one C.thetaStable ((C.isRoot_iff α).mp h)

theorem IsRoot.re_eq_zero (h : C.IsRoot α) (X : C.compactLie) :
    (α (C.ofReal ⟨X, X.2.1⟩)).re = 0 :=
  cartanRoot_re_eq_zero_of_mem_realKAlgebra C.thetaStable ((C.isRoot_iff α).mp h)
    ⟨X,X.2.1⟩ X.2.2

theorem IsRoot.im_eq_zero (h : C.IsRoot α) (X : C.splitLie) :
    (α (C.ofReal ⟨X, X.2.1⟩)).im = 0 :=
  cartanRoot_im_eq_zero_of_mem_pSpace C.thetaStable ((C.isRoot_iff α).mp h)
    ⟨X,X.2.1⟩ X.2.2

end Langlands.RealReductive.VoganCartan
