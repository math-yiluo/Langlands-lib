import Langlands.Representation.RealReductive.VoganNilradicalBasis
import Langlands.Representation.RealReductive.VoganSplitCentralizer
import Langlands.Representation.RealReductive.CompactLieTraceCasimir

/-! # The Cartan involution on the nilradical roots -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.RealReductive

open RealReductiveGroup
universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganCartan

variable (C : VoganCartan R)

/-- Pull a weight back by the Cartan involution. -/
def thetaWeight (α : Module.Dual ℂ C.complexLie) : Module.Dual ℂ C.complexLie :=
  α.comp ((R.lieCartan.baseChange ℂ).restrict fun _ hx => C.lieCartan_mem_complexLie hx)

theorem thetaWeight_compact (α : Module.Dual ℂ C.complexLie) (X : C.compactLie) :
    C.thetaWeight α (C.ofReal ⟨X,X.2.1⟩) = α (C.ofReal ⟨X,X.2.1⟩) := by
  unfold thetaWeight
  rw [LinearMap.comp_apply]
  apply congrArg α
  apply Subtype.ext
  exact congrArg (fun Y : R.lieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] Y)
    (R.mem_realKAlgebra_iff_lieCartan.mp X.2.2)

theorem thetaWeight_split (α : Module.Dual ℂ C.complexLie) (X : C.splitLie) :
    C.thetaWeight α (C.ofReal ⟨X,X.2.1⟩) = -α (C.ofReal ⟨X,X.2.1⟩) := by
  unfold thetaWeight
  rw [LinearMap.comp_apply, ← map_neg]
  apply congrArg α
  apply Subtype.ext
  change (1 : ℂ) ⊗ₜ[ℝ] R.lieCartan X = -((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))
  rw [R.mem_pSpace_iff_lieCartan.mp X.2.2, TensorProduct.tmul_neg]

variable {C} {α : Module.Dual ℂ C.complexLie}

theorem IsRoot.thetaWeight_eq_iff (h : C.IsRoot α) : C.thetaWeight α = α ↔ C.IsImaginaryRoot α := by
  constructor
  · intro he
    refine ⟨h, fun X => ?_⟩
    have hx := C.thetaWeight_split α X
    rw [he] at hx
    exact (mul_eq_zero.mp (show (2 : ℂ) * α (C.ofReal ⟨X,X.2.1⟩) = 0 by
      rw [two_mul, ← sub_neg_eq_add, ← hx, sub_self])).resolve_left (by norm_num)
  intro hi
  apply C.restrictWeight_bijective.1
  apply LinearMap.ext
  intro X
  obtain ⟨K,S,hK,hS,rfl⟩ := exists_cartan_compact_add_split C.thetaStable X
  rw [map_add,map_add]
  have hk : C.restrictWeight (C.thetaWeight α) K = C.restrictWeight α K :=
    C.thetaWeight_compact α ⟨K,K.2,hK⟩
  have hs : C.restrictWeight (C.thetaWeight α) S = -C.restrictWeight α S :=
    C.thetaWeight_split α ⟨S,S.2,hS⟩
  rw [hk,hs,show C.restrictWeight α S = 0 from hi.2 ⟨S,S.2,hS⟩,neg_zero]

theorem theta_mem_rootSpace {Y : R.complexLieAlgebra} (hY : Y ∈ C.rootSpace α) :
    R.complexLieCartan Y ∈ C.rootSpace (C.thetaWeight α) := by
  intro X
  let Z : C.complexLie := ⟨R.complexLieCartan X, C.lieCartan_mem_complexLie X.2⟩
  have he := congrArg R.complexLieCartan (hY Z)
  rw [LieEquiv.map_lie, map_smul, show R.complexLieCartan Z = X.val from
    R.complexLieCartan_involutive X] at he
  exact he

theorem IsRoot.thetaWeight (h : C.IsRoot α) : C.IsRoot (C.thetaWeight α) := by
  constructor
  · intro he
    apply h.1
    apply LinearMap.ext
    intro X
    let Z : C.complexLie := ⟨R.complexLieCartan X, C.lieCartan_mem_complexLie X.2⟩
    have hh := LinearMap.congr_fun he Z
    have hx : (⟨R.complexLieCartan Z,C.lieCartan_mem_complexLie Z.2⟩ : C.complexLie) = X :=
      Subtype.ext (R.complexLieCartan_involutive X)
    change α ⟨R.complexLieCartan Z,C.lieCartan_mem_complexLie Z.2⟩ = 0 at hh
    rw [hx] at hh
    exact hh
  obtain ⟨Y,hY,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2
  intro he
  have hz := theta_mem_rootSpace hY
  rw [he, Submodule.mem_bot] at hz
  exact hn (R.complexLieCartan.injective (hz.trans (map_zero _).symm))

/-- On a noncompact imaginary root space the involution is minus the identity. -/
theorem IsImaginaryRoot.theta_neg (h : C.IsImaginaryRoot α) (hn : ¬C.IsCompactImaginaryRoot α)
    {Y : R.complexLieAlgebra} (hY : Y ∈ C.rootSpace α) : R.complexLieCartan Y = -Y := by
  have hy := theta_mem_rootSpace hY
  rw [h.1.thetaWeight_eq_iff.mpr h] at hy
  let Z : C.rootSpace α := ⟨_, (C.rootSpace α).add_mem hy hY⟩
  apply eq_neg_of_add_eq_zero_left
  by_contra he
  have hnz : Z ≠ 0 := fun hz => he (congrArg Subtype.val hz)
  apply hn
  refine ⟨h, fun X hX => ?_⟩
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' Z hnz).mp h.1.finrank_eq_one ⟨X,hX⟩
  have hc' : c • (R.complexLieCartan Y + Y) = X := congrArg Subtype.val hc
  apply (R.mem_kAlgebra_iff_complexLieCartan).mpr
  rw [← hc',map_smul,map_add,R.complexLieCartan_involutive Y,add_comm]

end VoganCartan

namespace VoganCharacterData

variable (γ : VoganCharacterData R)
local notation "W" => Module.Dual ℂ γ.cartan.complexLie

theorem thetaWeight_mem_nilRoots (α : γ.nilRoots) : γ.cartan.thetaWeight α ∈ γ.nilRoots := by
  have h := (γ.isParabolicRoot_iff _).mp (γ.mem_nilRoots.mp α.property)
  rw [γ.mem_nilRoots,γ.isParabolicRoot_iff]
  refine ⟨h.1.thetaWeight,?_⟩
  unfold rootDegree
  rw [γ.cartan.thetaWeight_compact α (γ.cartan.compactDual γ.weight)]
  exact h.2

open private splitDual_eq_zero from Langlands.Representation.RealReductive.VoganSplitCentralizer

theorem positiveImaginary_iff (α : W) : γ.cartan.IsPositiveImaginaryRoot γ.weight α ↔
    γ.cartan.IsImaginaryRoot α ∧ α ∈ γ.nilRoots := by
  rw [γ.mem_nilRoots]
  by_cases hi : γ.cartan.IsImaginaryRoot α
  · have he (X : γ.cartan.complexLie) (hX : γ.cartan.IsCoroot α X) :
        γ.cartan.compactWeight γ.weight X = γ.weight X := by
      unfold VoganCartan.compactWeight
      rw [LinearMap.comp_apply]
      apply congrArg γ.weight
      obtain ⟨c,_,rfl⟩ := hi.1.coroot_pos_smul hX
      rw [map_smul, VoganCartan.rootDual, map_add, γ.cartan.compactProjection_of_split,
        map_smul, γ.cartan.compactProjection_of_compact]
      have hs : γ.cartan.ofReal ⟨γ.cartan.splitDual α,(γ.cartan.splitDual α).2.1⟩ = 0 := by
        apply Subtype.ext
        simp [VoganCartan.ofReal, splitDual_eq_zero γ hi]
      rw [hs]
    constructor
    · rintro ⟨_,X,hX,hp⟩
      exact ⟨hi,hi.1,X,hX,by rwa [he X hX]⟩
    · rintro ⟨_,_,X,hX,hp⟩
      exact ⟨hi,X,hX,by rwa [← he X hX]⟩
  · simp [VoganCartan.IsPositiveImaginaryRoot,hi]

end VoganCharacterData
end Langlands.RealReductive
