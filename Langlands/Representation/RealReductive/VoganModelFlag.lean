import Langlands.Representation.RealReductive.VoganSimpleCrossing
import Langlands.Representation.RealReductive.VoganCompactModel
import Langlands.Representation.RealReductive.CompactCartanKRootBasis

/-! # Compact flags along Cartans of the connected compact group -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive.RealReductiveGroup
open VoganLieResolution
open private rootSpace_eq_span_of_ne_zero from
  Langlands.Representation.RealReductive.CompactCartanKRootBasis
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)
local notation "C" => R.compactModel
variable {T : LieSubalgebra ℝ R.compactModel.lieAlgebra}

theorem compactModel_kAlgebra : (C).kAlgebra.toSubmodule = ⊤ := by
  rw [kAlgebra_toSubmodule,compactModel_realKAlgebra]
  exact Submodule.baseChange_top _

/-- A compact flag containing the real Cartan transported from the connected compact group. -/
structure CompactModelFlag (T : LieSubalgebra ℝ (C).lieAlgebra) where
  flag : CompactFlag R
  mem : ∀ Y : T, R.compactTmul 1 (R.compactModelReal Y) ∈ flag.H

theorem exists_compactModelFlag (ht : (C).IsCompactCartan T) : Nonempty (R.CompactModelFlag T) := by
  let S := Set.range fun Y : T => R.compactModelReal Y
  have hs : ∀ X ∈ S, ∀ Y ∈ S, ⁅X,Y⁆ = 0 := by
    rintro _ ⟨X,rfl⟩ _ ⟨Y,rfl⟩
    rw [← LieEquiv.map_lie,lie_eq_zero_of_isCartanSubalgebra ht.1 X.property Y.property,map_zero]
  obtain ⟨F,hF⟩ := exists_compactFlag R S hs
  exact ⟨F,fun Y => hF _ ⟨Y,rfl⟩ 1⟩

namespace CompactModelFlag
variable {R} (B : R.CompactModelFlag T)
local notation "F" => B.flag
local notation "b" => B.flag.basis
local notation "e" => R.compactModelComplex

def real : T →ₗ[ℝ] (F).H where
  toFun Y := ⟨(e) ((1 : ℂ) ⊗ₜ[ℝ] Y.val),B.mem Y⟩
  map_add' X Y := by
    apply Subtype.ext
    change (e) ((1 : ℂ) ⊗ₜ[ℝ] (X.val + Y.val)) = _
    rw [TensorProduct.tmul_add,map_add]; rfl
  map_smul' c X := by
    apply Subtype.ext
    change (e) ((1 : ℂ) ⊗ₜ[ℝ] (c • X.val)) = _
    rw [TensorProduct.tmul_smul]
    exact (e).toLinearEquiv.toLinearMap.map_smul_of_tower c ((1 : ℂ) ⊗ₜ[ℝ] X.val)

def point (Y : T) : (F).H := (-Complex.I) • B.real Y

theorem point_val (Y : T) : (B.point Y).val = R.compactTmul (-Complex.I) (R.compactModelReal Y) := by
  change (-Complex.I) • (e) ((1 : ℂ) ⊗ₜ[ℝ] Y.val) = _
  rw [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one,compactModelComplex_tmul]

def weight (i : Fin (b).n) : T →ₗ[ℝ] ℂ := (((b).w i).restrictScalars ℝ).comp B.real

theorem grades (Y : T) : (F).grades (B.point Y) = fun i => (B.weight i Y).im := by
  funext i
  change ((b).w i ((-Complex.I) • B.real Y)).re = ((b).w i (B.real Y)).im
  simp

theorem root_mem (i : Fin (b).n) : (e).symm ((b).b i) ∈ (C).rootSpace T (B.weight i) := by
  apply ((C).mem_rootSpace T).mpr
  intro Y
  apply (e).injective
  rw [LieHom.map_lie,map_smul,LieEquiv.coe_toLieHom,LieEquiv.apply_symm_apply]
  exact (LieModule.mem_weightSpace _ _).mp ((b).mem i) (B.real Y)

theorem compact (i : Fin (b).n) (hi : B.weight i ≠ 0) : (C).IsCompactRoot T (B.weight i) := by
  refine ⟨⟨hi,(Submodule.ne_bot_iff _).mpr ⟨_,B.root_mem i,?_⟩⟩,by rw [compactModel_kAlgebra]; exact le_top⟩
  exact (map_ne_zero_iff _ (e).symm.injective).mpr ((b).b.ne_zero i)

theorem distinct (ht : (C).IsCompactCartan T) (i j : Fin (b).n)
    (h : B.weight i = B.weight j) (hi : B.weight i ≠ 0) : i = j := by
  have hm := B.root_mem j
  rw [← h,rootSpace_eq_span_of_ne_zero (C) ht hi (B.root_mem i)
    ((map_ne_zero_iff _ (e).symm.injective).mpr ((b).b.ne_zero i))] at hm
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hm
  rw [← map_smul] at hz
  have hv := (e).symm.injective hz
  by_contra hn
  have he := congrArg (fun x => (b).b.repr x j) hv
  simp [hn] at he

theorem crossing (ht : (C).IsCompactCartan T) {Δ : Set (T →ₗ[ℝ] ℂ)} (hd : (C).IsPositiveSystem T Δ)
    {D : T} (hD : (C).InCompactChamber Δ D) {α : T →ₗ[ℝ] ℂ}
    (ha : IsSimpleRoot ((C).compactPositiveRoots Δ) α) :
    crossingSum ((F).grades (B.point D)) ((F).grades (B.point ((C).rootReflection T α D))) ≤ (α D).im := by
  rw [B.grades,B.grades]
  have : ConnectedSpace (Subgroup.connectedComponentOfOne R.maximalCompact) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  exact (C).crossingSum_simple ht hd hD ha B.weight B.compact (B.distinct ht)

end CompactModelFlag
end Langlands.RealReductive.RealReductiveGroup
