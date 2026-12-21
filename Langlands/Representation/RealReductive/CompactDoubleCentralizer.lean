import Langlands.Representation.RealReductive.CompactElementCentralizer
import Langlands.Representation.RealReductive.EllipticCartanSubgroupExpProof

/-! # The centralizer of the connected centralizer of a compact element -/

noncomputable section

set_option autoImplicit false

open Langlands.LinearLieGroup

universe u v

namespace Langlands.LinearLieGroup

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A]

omit [CompleteSpace A] in
/-- A maximal commutative subspace through a prescribed element, obtained by first
restricting to its commutant. -/
theorem exists_isMaximalCommutative_mem {𝔥 : Submodule ℝ A} {X : A} (hX : X ∈ 𝔥) :
    ∃ 𝔱, IsMaximalCommutative 𝔥 𝔱 ∧ X ∈ 𝔱 := by
  obtain ⟨𝔱, h𝔱⟩ := exists_isMaximalCommutative (𝔥 ⊓ LinearMap.ker (commutatorMap X))
  have hx : X ∈ 𝔱 := h𝔱.maximal X
    ⟨hX, commutatorMap_eq_zero_iff.mpr (.refl X)⟩
    (fun Y hY => commutatorMap_eq_zero_iff.mp (h𝔱.le hY).2)
  refine ⟨𝔱, ⟨h𝔱.le.trans inf_le_left, h𝔱.commute, ?_⟩, hx⟩
  intro Y hY hc
  exact h𝔱.maximal Y ⟨hY, commutatorMap_eq_zero_iff.mpr (hc X hx).symm⟩ hc

/-- Each element of a compact connected linear group with invariant positive form lies
in a connected abelian subgroup which is its own centralizer in that group. -/
theorem exists_connected_selfCentralizing_subgroup {K : Subgroup Aˣ}
    {B : LinearMap.BilinForm ℝ A} (hB : IsInvariantPositiveForm K B)
    (hK : IsCompact (K : Set Aˣ)) (hconn : IsConnected (K : Set Aˣ)) {u : Aˣ} (hu : u ∈ K) :
    ∃ T : Subgroup Aˣ, u ∈ T ∧ IsConnected (T : Set Aˣ) ∧
      K ⊓ Subgroup.centralizer (T : Set Aˣ) = T := by
  obtain ⟨X, hX, hXu⟩ := subset_expUnit_image_of_isCompact hB le_rfl hK hconn hu
  obtain ⟨𝔱, h𝔱, hXt⟩ := exists_isMaximalCommutative_mem hX
  refine ⟨expSubgroup 𝔱 h𝔱.commute, ⟨X, hXt, hXu⟩, ?_, le_antisymm ?_ ?_⟩
  · exact 𝔱.convex.isConnected ⟨0, 𝔱.zero_mem⟩ |>.image _ (continuous_expUnit A).continuousOn
  · intro k hk
    apply mem_expSubgroup.mpr
    apply exists_mem_expUnit_eq_of_commute hB le_rfl hK hconn h𝔱 hk.1
    intro Y hY
    apply commute_of_forall_commute_exp
    intro t
    have hc := Subgroup.mem_centralizer_iff.mp hk.2 (expUnit A (t • Y))
      ⟨_, 𝔱.smul_mem t hY, rfl⟩
    exact congrArg Units.val hc.symm
  · rintro _ ⟨Y, hY, rfl⟩
    refine ⟨expUnit_mem_of_mem_lieSubmodule hK.isClosed (h𝔱.le hY),
      Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨Z, hZ, rfl⟩
    exact Units.ext (h𝔱.commute Z hZ Y hY).exp_left.exp_right.eq

end Langlands.LinearLieGroup

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

/-- The maximal compact subgroup is connected when the ambient group is connected,
by projection in the Cartan decomposition. -/
theorem isConnected_compactToUnits_range_of_connectedSpace [ConnectedSpace G] :
    IsConnected (R.compactToUnits.range : Set Aˣ) := by
  obtain ⟨e, -⟩ := (cartanDecomposition A G R).1
  let f : G → R.maximalCompact := fun g => (e.symm g).1
  have hf : Function.Surjective f := fun k => ⟨e (k, 0), by simp [f]⟩
  let : ConnectedSpace R.maximalCompact := hf.connectedSpace (continuous_fst.comp e.symm.continuous)
  rw [MonoidHom.coe_range]
  exact isConnected_range R.isClosedEmbedding_compactToUnits.continuous

/-- If `u` commutes with a Lie algebra element, its exponential lies in the
identity component of the centralizer of `u` in the realized group. -/
private theorem exp_mem_identityComponent_of_commute (u : Aˣ) (X : R.lieAlgebra)
    (hc : Commute (u : A) (X : A)) :
    R.toUnits (R.exp X) ∈ Langlands.LinearLieGroup.identityComponent
      (R.toUnits.range ⊓ Subgroup.centralizer {u}) := by
  have h (s : ℝ) : expUnit A (s • (X : A)) ∈ R.toUnits.range ⊓ Subgroup.centralizer {u} := by
    refine ⟨⟨R.exp (s • X), ?_⟩, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    · apply Units.ext
      rw [R.coe_toUnits_exp, coe_expUnit]
      rfl
    · exact Units.ext (hc.smul_right s).exp_right.symm.eq
  have h1 := expUnit_smul_mem_identityComponent h 1
  rw [one_smul] at h1
  rw [R.toUnits_exp]
  exact h1

/-- For `u` in the maximal compact subgroup of a connected real reductive group, every
realized group element centralizing the identity component of the centralizer of `u`
lies in that component. -/
theorem mem_connectedCentralizer_of_commute [ConnectedSpace G] {u g : Aˣ}
    (hu : u ∈ R.compactToUnits.range) (hg : g ∈ R.toUnits.range)
    (hc : ∀ x ∈ connectedComponentIn {x | x ∈ R.toUnits.range ∧ u * x = x * u} 1,
      g * x = x * g) :
    g ∈ connectedComponentIn {x | x ∈ R.toUnits.range ∧ u * x = x * u} 1 := by
  let Z := R.toUnits.range ⊓ Subgroup.centralizer ({u} : Set Aˣ)
  have hZ : connectedComponentIn {x | x ∈ R.toUnits.range ∧ u * x = x * u} 1 =
      (Langlands.LinearLieGroup.identityComponent Z : Set Aˣ) := by
    have he : {x | x ∈ R.toUnits.range ∧ u * x = x * u} = (Z : Set Aˣ) := by
      ext x
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Z, Subgroup.mem_inf,
        Subgroup.mem_centralizer_singleton_iff, eq_comm (a := x * u)]
    rw [he, connectedComponentIn_eq_image Z.one_mem, coe_identityComponent]
    rfl
  rw [hZ] at hc ⊢
  obtain ⟨T, huT, hT, hcent⟩ := exists_connected_selfCentralizing_subgroup
    R.isInvariantPositiveForm_compactToUnits_range R.isCompact_compactToUnits_range
    R.isConnected_compactToUnits_range_of_connectedSpace hu
  have hTK : T ≤ R.compactToUnits.range := hcent ▸ inf_le_left
  have hTZ : T ≤ Langlands.LinearLieGroup.identityComponent Z := by
    change (T : Set Aˣ) ⊆ (Langlands.LinearLieGroup.identityComponent Z : Set Aˣ)
    rw [← hZ]
    refine hT.isPreconnected.subset_connectedComponentIn T.one_mem ?_
    intro x hx
    obtain ⟨t, ht⟩ := hTK hx
    have hx' := show x ∈ R.compactToUnits.range ⊓ Subgroup.centralizer (T : Set Aˣ) from
      hcent.symm ▸ (show x ∈ T from hx)
    exact ⟨⟨(t : G), ht⟩, Subgroup.mem_centralizer_iff.mp hx'.2 u huT⟩
  obtain ⟨g', rfl⟩ := hg
  obtain ⟨e, he⟩ := (cartanDecomposition A G R).1
  obtain ⟨⟨k, X⟩, hkX⟩ := e.surjective g'
  rw [he] at hkX
  subst g'
  have hfix (t : R.maximalCompact) (ht : R.compactToUnits t ∈ T) :
      Commute (t : G) (k : G) ∧ R.adjoint (t : G) (X : R.lieAlgebra) = X := by
    apply (R.commute_cartanMap_iff t k X).mp
    apply R.toUnits_injective
    rw [map_mul, map_mul]
    exact (hc _ (hTZ ht)).symm
  rw [R.cartanMap_apply, map_mul]
  apply (Langlands.LinearLieGroup.identityComponent Z).mul_mem
  · apply hTZ
    rw [← hcent]
    refine ⟨⟨k, rfl⟩, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro x hx
    obtain ⟨t, rfl⟩ := hTK hx
    exact ((hfix t hx).1.map R.toUnits).eq
  · apply R.exp_mem_identityComponent_of_commute
    obtain ⟨t, ht⟩ := hu
    rw [← ht] at huT ⊢
    exact (R.adjoint_eq_self_iff_commute _ _).mp (hfix t huT).2

end Langlands.RealReductive.RealReductiveGroup
