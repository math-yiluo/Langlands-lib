import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.SplitComponentProductProof
import Langlands.Representation.RealReductive.ZeroGroupIdentityComponentCompactCentreStatement

/-! # The centre of the identity component of the norm-one group -/

noncomputable section

open NormedSpace Langlands.Shimura

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

private theorem commute_lie_of_commute_exp (a : 𝔸)
    (ha : ∀ X : R.lieAlgebra, Commute a (R.toUnits (R.exp X) : 𝔸)) (X : R.lieAlgebra) :
    Commute a (X : 𝔸) := by
  have he (t : ℝ) : a * NormedSpace.exp (t • (X : 𝔸)) =
      NormedSpace.exp (t • (X : 𝔸)) * a := by
    simpa only [R.coe_toUnits_exp, SetLike.val_smul] using (ha (t • X)).eq
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (X : 𝔸))) (X : 𝔸) 0 := by
    simpa using hasDerivAt_exp_smul_const (X : 𝔸) (0 : ℝ)
  have hl := hd.const_mul a
  have hr := hd.mul_const a
  rw [funext he] at hl
  exact hl.unique hr

/-- A central element fixes the Lie algebra under the adjoint action. -/
theorem RealReductiveGroup.adjoint_eq_self_of_mem_center {z : G} (hz : z ∈ Subgroup.center G)
    (X : R.lieAlgebra) : R.adjoint z X = X := by
  apply (R.adjoint_eq_self_iff_commute z X).mpr
  apply commute_lie_of_commute_exp R
  intro Y
  have h : Commute z (R.exp Y) := (Subgroup.mem_center_iff.mp hz _).symm
  exact h.map ((Units.coeHom 𝔸).comp R.toUnits)

/-- In a connected group, its centre lies in every compact Cartan subgroup. -/
theorem RealReductiveGroup.center_le_compactCartanSubgroup [ConnectedSpace G]
    (𝔱 : LieSubalgebra ℝ R.lieAlgebra) : Subgroup.center G ≤ R.compactCartanSubgroup 𝔱 := by
  intro z hz
  refine ⟨?_, fun X _ => R.adjoint_eq_self_of_mem_center hz X⟩
  change z ∈ connectedComponent (1 : G)
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact Set.mem_univ _

private theorem mem_maximalCompact_of_commute_lie (hR : R.IsInnerType) {g : G}
    (hg : g ∈ R.zeroGroup)
    (hcomm : ∀ X : R.lieAlgebra, Commute (R.toUnits g : 𝔸) (X : 𝔸)) :
    g ∈ R.maximalCompact := by
  let Z : R.lieAlgebra := ⟨R.logGram g, R.logGram_mem_lieAlgebra g⟩
  have hZ : Z ∈ R.lieSplitComponent := by
    apply R.mem_lieSplitComponent_iff_commute.mpr
    refine ⟨R.dagger_logGram g, fun X => ?_⟩
    have hdagger : Commute (X : 𝔸) (R.dagger (R.toUnits g : 𝔸)) := by
      have h := congrArg R.dagger (hcomm (R.daggerLie X)).eq
      exact (by simpa only [R.coe_daggerLie, R.dagger.apply_mul, R.dagger.apply_apply] using h :
        (X : 𝔸) * R.dagger (R.toUnits g : 𝔸) = R.dagger (R.toUnits g : 𝔸) * (X : 𝔸))
    exact (ParabolicPair.commute_logGram (hdagger.mul_right (hcomm X).symm)).symm
  have hs := splitComponentProduct 𝔸 G R
  obtain ⟨d, b, hb⟩ := hs.2.1.1
  have hzero := (hs.2.2 hR).2 d b hb
  obtain ⟨g', hg', he⟩ := hzero.2.2 g hg
  have hprod : R.exp Z = g' * g := by
    apply R.toUnits_injective
    apply Units.ext
    rw [R.coe_toUnits_exp, map_mul, Units.val_mul, he, AlgebraInvolution.units_val]
    exact R.exp_logGram g
  have hZ₀ : Z = 0 :=
    (hs.2.1.2 d b hb).2.2.2.2.2.2 Z hZ
      ((hzero.1 _).mp (hprod ▸ R.zeroGroup.mul_mem hg' hg))
  have hlog : R.logGram g = 0 := congrArg Subtype.val hZ₀
  have hgram := R.exp_logGram g
  rw [hlog, NormedSpace.exp_zero] at hgram
  exact (R.mem_maximalCompact_iff_dagger_mul_self g).mpr hgram.symm

/-- The centre of the identity component of the norm-one subgroup is compact. -/
theorem zeroGroupIdentityComponentCompactCentre :
    ZeroGroupIdentityComponentCompactCentreStatement R := by
  intro hR
  let H := Subgroup.connectedComponentOfOne R.zeroGroup
  let j : H →* G := R.zeroGroup.subtype.comp H.subtype
  have hj : Topology.IsClosedEmbedding (j : H → G) :=
    R.isClosed_zeroGroup.isClosedEmbedding_subtypeVal.comp
      (isClosed_connectedComponent (x := (1 : R.zeroGroup))).isClosedEmbedding_subtypeVal
  let : T2Space G := R.t2Space
  let : T2Space H := hj.isEmbedding.t2Space
  have hclosed : IsClosed (Subgroup.center H : Set H) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  refine (hj.isCompact_preimage R.isCompact_maximalCompact).of_isClosed_subset hclosed ?_
  intro z hz
  change j z ∈ R.maximalCompact
  refine mem_maximalCompact_of_commute_lie R hR (z : R.zeroGroup).property
    (commute_lie_of_commute_exp R _ ?_)
  obtain ⟨hcentral, e, he⟩ := ((splitComponentProduct 𝔸 G R).2.2 hR).1
  intro X
  let x := e.symm (R.exp X)
  have hproj_one : (e.symm (1 : G)).1 = 1 := by
    rw [map_one]
    rfl
  have hx : x.1 ∈ H := by
    change (e.symm (R.exp X)).1 ∈ connectedComponent (1 : R.zeroGroup)
    rw [← hproj_one]
    exact (e.symm.continuous.fst.mapsTo_connectedComponent (1 : G))
      (R.exp_mem_connectedComponentOfOne X)
  let m : H := ⟨x.1, hx⟩
  have hm : Commute (j z) (x.1 : G) :=
    (show Commute z m from (Subgroup.mem_center_iff.mp hz m).symm).map j
  have hs : Commute (j z) (x.2 : G) := Subgroup.mem_center_iff.mp (hcentral x.2.property) _
  have hex : R.exp X = (x.1 : G) * (x.2 : G) := (e.apply_symm_apply _).symm.trans (he x)
  rw [hex]
  exact (hm.mul_right hs).map ((Units.coeHom 𝔸).comp R.toUnits)

end Langlands.RealReductive
