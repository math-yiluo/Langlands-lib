import Langlands.Representation.RealReductive.VoganCutPair
import Langlands.Representation.RealReductive.ComplexifiedPositiveAdjointForm

/-! # Compact Cartan curves in a second matrix realization -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive.VoganCartan
open RealReductiveGroup Langlands.Algebra.IsPositiveAdjointForm
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (C : VoganCartan R)

/-- A complex subspace containing the real compact Cartan contains the whole
compact part of the complex Cartan. -/
theorem compact_le_of_real (S : Submodule ℂ R.complexLieAlgebra)
    (h : ∀ X : C.compactLie, (1 : ℂ) ⊗ₜ[ℝ] X.val ∈ S) :
    C.complexLie ⊓ R.kAlgebra.toSubmodule ≤ S := by
  have hp (Y : C.complexLie) : (C.compactProjection Y).val ∈ S := by
    induction Y using C.complexLie_induction with
    | mem X =>
      obtain ⟨K,T,hK,hT,rfl⟩ := exists_cartan_compact_add_split C.thetaStable X
      have he : C.ofReal (K + T) = C.ofReal K + C.ofReal T := map_add C.ofRealLinear K T
      rw [he,map_add,show C.compactProjection (C.ofReal K) = C.ofReal K from
        C.compactProjection_of_compact ⟨K,K.2,hK⟩,
        show C.compactProjection (C.ofReal T) = 0 from C.compactProjection_of_split ⟨T,T.2,hT⟩,
        add_zero]
      exact h ⟨K,K.2,hK⟩
    | zero => rw [map_zero]; exact S.zero_mem
    | add Y Z hy hz => rw [map_add]; exact S.add_mem hy hz
    | smul c Y hy => rw [map_smul]; exact S.smul_mem c hy
  rintro Y ⟨hy,hk⟩
  have he : (C.compactProjection ⟨Y,hy⟩).val = Y := by
    change (2 : ℂ)⁻¹ • (Y + R.complexLieCartan Y) = Y
    rw [R.mem_kAlgebra_iff_complexLieCartan.mp hk,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  exact he ▸ hp ⟨Y,hy⟩

theorem compact_of_tmul {X : R.lieAlgebra}
    (hx : (1 : ℂ) ⊗ₜ[ℝ] X ∈ C.complexLie) (hk : (1 : ℂ) ⊗ₜ[ℝ] X ∈ R.kAlgebra) :
    X ∈ C.compactLie := by
  have hre (Y : C.complexLie) (c : ℂ) : reTensor R.lieAlgebra (c • Y.val) ∈ C.lie := by
    induction Y using C.complexLie_induction generalizing c with
    | mem Z =>
      change reTensor R.lieAlgebra (c • ((1 : ℂ) ⊗ₜ[ℝ] Z.val)) ∈ C.lie
      rw [TensorProduct.smul_tmul',reTensor_tmul]
      exact C.lie.smul_mem _ Z.property
    | zero => simp
    | add Y Z hy hz => rw [Submodule.coe_add,smul_add,map_add]; exact C.lie.add_mem (hy c) (hz c)
    | smul a Y hy => rw [Submodule.coe_smul_of_tower,smul_smul]; exact hy _
  refine ⟨?_,R.mem_realKAlgebra_iff_lieCartan.mpr ?_⟩
  · simpa using hre ⟨_,hx⟩ 1
  · have he := R.mem_kAlgebra_iff_complexLieCartan.mp hk
    rw [R.complexLieCartan_tmul] at he
    simpa using congrArg (reTensor R.lieAlgebra) he

theorem unique_velocity {c : ℝ → R.maximalCompact} {x y : R.complexLieAlgebra}
    (hx : R.IsPairTangent c x) (hy : R.IsPairTangent c y) : x = y := by
  obtain ⟨_,X,rfl,hX⟩ := hx
  obtain ⟨_,Y,rfl,hY⟩ := hy
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  exact congrArg (fun Z : R.lieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] Z) (Subtype.ext (hX.unique hY))

variable {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (D : RealReductiveGroup A H)

/-- An identification of the maximal compact of a group with the compact
Cartan through the same units of the real algebra. -/
structure CompactMatch where
  equiv : D.maximalCompact ≃* C.compactSubgroup
  units : ∀ k, R.toUnits (equiv k : G) = D.toUnits (k : H)

namespace CompactMatch
variable {C D} (E : C.CompactMatch D)

theorem continuous_equiv : Continuous E.equiv := by
  apply continuous_induced_rng.mpr
  apply R.isEmbedding.continuous_iff.mpr
  exact (D.isEmbedding.continuous.comp continuous_subtype_val).congr (fun k => (E.units k).symm)

theorem continuous_symm : Continuous E.equiv.symm := by
  apply continuous_induced_rng.mpr
  apply D.isEmbedding.continuous_iff.mpr
  refine (R.isEmbedding.continuous.comp continuous_subtype_val).congr (fun k => ?_)
  exact (E.equiv.apply_symm_apply k ▸ E.units (E.equiv.symm k) : R.toUnits (k : G) = _)

include E in
theorem mem_lie (X : C.compactLie) : (X.val : A) ∈ D.lieAlgebra := by
  let := moduleNormedRing A
  apply D.mem_lieAlgebra.mpr
  intro t
  let k : C.compactSubgroup := ⟨R.exp (t • X.val),C.exp_mem_subgroup (C.lie.smul_mem t X.2.1),
    R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem t X.2.2)⟩
  refine ⟨(E.equiv.symm k).val,?_⟩
  rw [← E.units,E.equiv.apply_symm_apply]
  exact R.coe_toUnits_exp _

/-- Lift an ambient tangent curve with Cartan velocity through the compact identification. -/
theorem lift {c : ℝ → D.maximalCompact} {x : R.complexLieAlgebra}
    (hx : x ∈ C.complexLie)
    (ht : R.IsPairTangent (fun t => C.toMaximalCompact (E.equiv (c t))) x) :
    ∃ y, D.IsPairTangent c y := by
  have hk : x ∈ R.kAlgebra := R.harishChandraPair_isCompatible.tangent_mem_kAlgebra
    (fun t => C.toMaximalCompact (E.equiv (c t))) x ht
  obtain ⟨h₀,X,rfl,hX⟩ := ht
  let Y : D.lieAlgebra := ⟨X,E.mem_lie ⟨X,C.compact_of_tmul hx hk⟩⟩
  refine ⟨_,?_,Y,rfl,?_⟩
  · apply E.equiv.injective
    rw [map_one]
    exact Subtype.ext (congrArg (fun k : R.maximalCompact => (k : G)) h₀)
  · change HasDerivAt (fun t => (R.toUnits (E.equiv (c t) : G) : A)) (X : A) 0 at hX
    simp only [E.units] at hX
    exact hX

end CompactMatch
end Langlands.RealReductive.VoganCartan
