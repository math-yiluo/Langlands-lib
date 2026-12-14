import Langlands.Representation.RealReductive.CompactCartanUpwardWeightBound
import Langlands.Representation.RealReductive.CompactHighestInduction
import Langlands.Representation.RealReductive.CompactCartanKWeightBasis
import Langlands.Representation.RealReductive.ZuckermanTranslationDetection

/-! # Compact highest weights in projected tensors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Archimedean FiniteVectors
open scoped TensorProduct

universe u v w z r

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [ConnectedSpace G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {X₀ : 𝔱}

local notation "W" => 𝔱 →ₗ[ℝ] ℂ
local notation "P" => R.compactPositiveRoots Δ

private theorem exists_detected_weight (ht : R.IsCompactCartan 𝔱) (hp : ∀ a ∈ Δ, 0 < (a X₀).im)
    {V : Type w} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {σ : Representation ℂ R.maximalCompact V} {d : R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hσ : R.IsKTypeDifferential σ d) {E : Type z} [AddCommGroup E] [Module ℂ E]
    (p : V →ₗ[ℂ] E) (hn : ∃ v, p v ≠ 0) :
    ∃ (ν : W) (x : V), x ∈ R.compactCartanKWeightSpace ht d ν ∧ p x ≠ 0 ∧
      ∀ a ∈ P, ∀ Y : R.kAlgebra, (Y : R.complexLieAlgebra) ∈ R.rootSpace 𝔱 a → p (d Y x) = 0 := by
  classical
  let S := {c : ℂ | ∃ (ν : W) (x : V), x ∈ R.compactCartanKWeightSpace ht d ν ∧ p x ≠ 0 ∧ ν X₀ = c}
  have hs : S.Finite := by
    apply (d (R.complexCartanInKEquiv ht (R.complexCartanOne X₀))).finite_hasEigenvalue.subset
    rintro _ ⟨ν, x, hx, hnz, rfl⟩
    exact (Submodule.ne_bot_iff _).mpr ⟨x, Module.End.mem_eigenspace_iff.mpr
      ((R.mem_compactCartanKWeightSpace ht).mp hx X₀), fun h => hnz (h ▸ map_zero p)⟩
  have hne : S.Nonempty := by
    by_contra h
    have hl : ⊤ ≤ LinearMap.ker p := by
      rw [← hσ.iSup_cartan_weightSpace ht]
      refine iSup_le fun ν x hx => LinearMap.mem_ker.mpr ?_
      exact by_contra fun he => h ⟨_, ν, x, hx, he, rfl⟩
    obtain ⟨v, hv⟩ := hn
    exact hv (hl (Submodule.mem_top))
  obtain ⟨c, hc, hmax⟩ := hs.toFinset.exists_max_image Complex.im (by simpa using hne)
  obtain ⟨ν, x, hx, hnx, rfl⟩ := hs.mem_toFinset.mp hc
  refine ⟨ν, x, hx, hnx, ?_⟩
  intro a ha Y hY
  have hy : d Y x ∈ R.compactCartanKWeightSpace ht d (ν + a) := by
    simpa only [one_smul, pow_one] using R.pow_mem_compactCartanKWeightSpace ht d hY hx 1
  by_contra hnz
  have h := hmax _ (hs.mem_toFinset.mpr ⟨_, _, hy, hnz, rfl⟩)
  rw [LinearMap.add_apply, Complex.add_im] at h
  exact (lt_add_of_pos_right _ (hp a ha.1)).not_ge h

variable {X : GKModule.{u,v,w} R} {F : GKModule.{u,v,z} R} {Y : GKModule.{u,v,r} R}

/-- A nonzero compact-stable subspace contains a compact highest vector. -/
theorem exists_compactHighest_in_subspace (ht : R.IsCompactCartan 𝔱) (hp : ∀ a ∈ Δ, 0 < (a X₀).im)
    (S : Submodule ℂ X.Space) (hS : ∀ k, ∀ x ∈ S, X.compactAction k x ∈ S) (hne : S ≠ ⊥) :
    ∃ (ν : W) (x : X.Space), x ∈ S ∧ x ≠ 0 ∧ x ∈ R.compactCartanHighestWeightSpace P X.lieAction ν := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hne
  have hd : R.IsKTypeDifferential X.compactAction (X.lieAction.comp R.kAlgebra.incl) :=
    ⟨X.compatible.2.1, fun γ Y => X.compatible.2.2.1 γ Y⟩
  let U := orbitSubrepresentation X.compactAction v
  have : FiniteDimensional ℂ U.toSubmodule := X.compatible.1 v
  obtain ⟨ν, x, hw, hx, hk⟩ := R.exists_detected_weight ht hp (hd.subaction_spec U)
    U.toSubmodule.subtype ⟨⟨v, self_mem_orbitSpan _ v⟩, hv0⟩
  let T : Subrepresentation X.compactAction := ⟨S, fun k _ => hS k _⟩
  refine ⟨ν, x, orbitSpan_le _ v T hv x.property, hx, ?_⟩
  rw [← R.compactCartanKHighestWeightSpace_restrict ht]
  exact (R.mem_compactCartanKHighestWeightSpace ht).mpr
    ⟨fun Z => congrArg Subtype.val ((R.mem_compactCartanKWeightSpace_iff_complex ht).mp hw Z), hk⟩

/-- The images of tensors with a fixed compact highest vector contain a nonzero
compact highest vector at most the specified height. -/
def HasProjectedHeightBound (Δ : Set (W)) (X₀ : 𝔱) (H : ℝ)
    (X : GKModule.{u,v,w} R) (F : GKModule.{u,v,z} R) (Y : GKModule.{u,v,r} R)
    (p : X.Space ⊗[ℂ] F.Space →ₗ[ℂ] Y.Space) (x : X.Space) : Prop :=
  ∃ (ν : W) (f : F.Space), p (x ⊗ₜ[ℂ] f) ≠ 0 ∧
    p (x ⊗ₜ[ℂ] f) ∈ R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) Y.lieAction ν ∧ (ν X₀).im ≤ H

set_option maxHeartbeats 600000 in
/-- Among finite-factor weights detected after tensoring with a compact highest
vector, choose one of maximal height. All positive compact operators then vanish
after projection. -/
theorem projectedHeightBound [FiniteDimensional ℂ F.Space]
    (ht : R.IsCompactCartan 𝔱) (hd : R.IsPositiveSystem 𝔱 Δ) (hp : ∀ a ∈ Δ, 0 < (a X₀).im)
    {ν μ : W} {x : X.Space} (hx : x ∈ R.compactCartanHighestWeightSpace P X.lieAction ν)
    {f₀ : F.Space} (hf : R.IsCyclicFullHighestWeightVector Δ F.lieAction μ f₀)
    {p : X.Space ⊗[ℂ] F.Space →ₗ[ℂ] Y.Space} (hi : (X.tensor F).IsIntertwiner Y p)
    (hn : ∃ f, p (x ⊗ₜ[ℂ] f) ≠ 0) :
    R.HasProjectedHeightBound Δ X₀ ((ν X₀).im + (μ X₀).im) X F Y p x := by
  have hσ : R.IsKTypeDifferential F.compactAction (F.lieAction.comp R.kAlgebra.incl) :=
    ⟨F.compatible.2.1, fun γ Y => F.compatible.2.2.1 γ Y⟩
  obtain ⟨η, f, hw, hnf, hk⟩ := R.exists_detected_weight ht hp hσ
    (p.comp (TensorProduct.mk ℂ X.Space F.Space x)) hn
  have hfw : f ∈ R.compactCartanWeightSpace F.lieAction η :=
    R.mem_compactCartanWeightSpace.mpr ((R.mem_compactCartanKWeightSpace ht).mp hw)
  have hf0 : f ≠ 0 := fun h => hnf (by rw [h, map_zero])
  obtain ⟨hxw, hxk⟩ := R.mem_compactCartanHighestWeightSpace.mp hx
  have hlie (Z) : Y.lieAction Z (p (x ⊗ₜ[ℂ] f)) =
      p (X.lieAction Z x ⊗ₜ[ℂ] f + x ⊗ₜ[ℂ] F.lieAction Z f) := (hi.2 Z _).symm
  refine ⟨ν + η, f, hnf, R.mem_compactCartanHighestWeightSpace.mpr
    ⟨R.mem_compactCartanWeightSpace.mpr ?_, ?_⟩, ?_⟩
  · intro Z
    rw [hlie, R.mem_compactCartanWeightSpace.mp hxw, R.mem_compactCartanWeightSpace.mp hfw,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, LinearMap.add_apply, add_smul,
      map_add, map_smul, map_smul]
  · intro a ha Z hZ
    rw [hlie, hxk a ha Z hZ, TensorProduct.zero_tmul, zero_add]
    exact hk a ha ⟨Z, ha.2.2 hZ⟩ hZ
  · rw [LinearMap.add_apply, Complex.add_im]
    exact add_le_add_right (R.compactCartanFullWeight_le_of_highestWeight ht hd hf X₀
      (fun a ha => (hp a ha).le) η ((R.mem_compactCartanFullWeights 𝔱).mpr ⟨f, hfw, hf0⟩)) _

end Langlands.RealReductive.RealReductiveGroup
