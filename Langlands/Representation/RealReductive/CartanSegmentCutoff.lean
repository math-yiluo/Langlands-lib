import Langlands.Analysis.SegmentLogCutoff
import Langlands.Representation.RealReductive.ConnectedCartanCommutativity
import Langlands.Representation.RealReductive.LieAlgebraJordan
import Langlands.Representation.RealReductive.CartanSubgroupPolar

/-! # Simultaneous invariant localization on Cartan subgroups -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Analysis Filter Set
open scoped ContDiff _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

open private regularTrace_eq_zero_of_isNilpotent from Langlands.Representation.RealReductive.LieAlgebraJordan
open private daggerLie_mem_of_thetaStable from Langlands.Representation.RealReductive.CartanSubgroupPolar

/-- The cone of elements normal with respect to the positive involution. -/
def normalCone : Set A := {x | Commute (R.dagger x) x}

theorem isClosed_normalCone : IsClosed R.normalCone := by
  have hd : Continuous R.dagger := R.dagger.linear.continuous_of_finiteDimensional
  exact isClosed_eq (hd.mul continuous_id) (continuous_id.mul hd)

theorem smul_mem_normalCone (x : A) (hx : x ∈ R.normalCone) (t : ℝ) :
    t • x ∈ R.normalCone := by
  change R.dagger (t • x) * (t • x) = (t • x) * R.dagger (t • x)
  rw [R.dagger.apply_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, (show R.dagger x * x = x * R.dagger x from hx)]

theorem eq_zero_of_mem_normalCone (x : A) (hx : x ∈ R.normalCone) (hn : IsNilpotent x) :
    x = 0 := by
  by_contra h
  have hpos := R.dagger_isPositive x h
  have hn' : IsNilpotent (R.dagger x * x) := by
    obtain ⟨n,hn⟩ := hn
    exact ⟨n,by rw [(show Commute (R.dagger x) x from hx).mul_pow, hn, mul_zero]⟩
  exact hpos.ne' (regularTrace_eq_zero_of_isNilpotent hn')

variable [ConnectedSpace G] {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

theorem sub_one_mem_normalCone_of_mem_cartanSubgroup (h₀ : R.zeroGroup = ⊤)
    (hh : R.IsThetaStableCartan 𝔥) (x : R.cartanSubgroup 𝔥) :
    (R.toUnits (x.val : G) : A) - 1 ∈ R.normalCone := by
  obtain ⟨g,hg⟩ := R.dagger_mem_range (x.val : G)
  let y : R.zeroGroup := ⟨g,by rw [h₀]; trivial⟩
  have hy : y ∈ R.cartanSubgroup 𝔥 := by
    intro X hX
    apply (R.adjoint_eq_self_iff_commute _ _).mpr
    have hc := (R.adjoint_eq_self_iff_commute _ _).mp
      (R.mem_cartanSubgroup.mp x.property _ (daggerLie_mem_of_thetaStable R hh hX))
    have he := congrArg R.dagger hc.eq.symm
    change Commute (R.toUnits g : A) (X : A)
    rw [hg]
    change R.dagger (R.toUnits (x.val : G) : A) * (X : A) = (X : A) * R.dagger _
    rw [R.dagger.apply_mul, R.dagger.apply_mul] at he
    simpa only [show (R.daggerLie X : A) = R.dagger (X : A) from rfl, R.dagger.apply_apply] using he
  have hc := R.commute_of_mem_cartanSubgroup_of_connected hh.1 hy x.property
  have he := congrArg (fun z : R.zeroGroup => (R.toUnits (z : G) : A)) hc.eq
  change (R.toUnits (g * (x.val : G)) : A) = (R.toUnits ((x.val : G) * g) : A) at he
  rw [map_mul, map_mul, hg, Units.val_mul, Units.val_mul] at he
  let a := (R.toUnits (x.val : G) : A)
  change Commute (R.dagger (a - 1)) (a - 1)
  rw [R.dagger.linear.map_sub, R.dagger.apply_one]
  exact ((show Commute (R.dagger a) a from he).sub_left (Commute.one_left _)).sub_right
    (Commute.one_right _)

/-- One invariant smooth function localizes simultaneously on finitely many
θ-stable Cartans. Its closed support in the algebra lies in the segment
logarithm domain. -/
theorem exists_cartanSegmentCutoff (h₀ : R.zeroGroup = ⊤)
    {ι : Type*} [Finite ι] (H : ι → LieSubalgebra ℝ R.lieAlgebra)
    (hh : ∀ i, R.IsThetaStableCartan (H i))
    (U : ∀ i, Set (R.cartanSubgroup (H i))) (hU : ∀ i, U i ∈ 𝓝 1) :
    ∃ χ : A → ℝ, ContDiff ℝ ∞ χ ∧ χ =ᶠ[𝓝 1] 1 ∧
      (∀ (e : A ≃ₐ[ℝ] A) (a : A), χ (e a) = χ a) ∧ tsupport χ ⊆ segmentLogDomain A ∧
      ∀ i (x : R.cartanSubgroup (H i)), (R.toUnits (x.val : G) : A) ∈ tsupport χ →
        x ∈ U i := by
  let f (i : ι) (x : R.cartanSubgroup (H i)) : A := R.toUnits (x.val : G)
  have he : ∀ i, _root_.Topology.IsEmbedding (f i) := fun _ =>
    Units.isOpenEmbedding_val.isEmbedding.comp (R.isEmbedding.comp
      (_root_.Topology.IsEmbedding.subtypeVal.comp _root_.Topology.IsEmbedding.subtypeVal))
  have hu : ∀ᶠ a : A in 𝓝 1, ∀ i, ∀ x, f i x = a → x ∈ U i := by
    rw [eventually_all]
    intro i
    have h := hU i
    rw [(he i).isInducing.nhds_eq_comap, show f i 1 = 1 by simp [f]] at h
    obtain ⟨V,hV,hsub⟩ := mem_comap.mp h
    filter_upwards [hV] with a ha x hx
    exact hsub (show f i x ∈ V from hx.symm ▸ ha)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨χ,hχ,h1,hinv,hlog,hs⟩ := exists_segmentLog_cutoff R.isClosed_normalCone
    (fun x hx t _ => R.smul_mem_normalCone x hx t) R.eq_zero_of_mem_normalCone hε
  refine ⟨χ,hχ,h1,hinv,hlog,fun i x hx => hball (a := f i x) ?_ i x rfl⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact hs _ hx (R.sub_one_mem_normalCone_of_mem_cartanSubgroup h₀ (hh i) x)

end Langlands.RealReductive.RealReductiveGroup
