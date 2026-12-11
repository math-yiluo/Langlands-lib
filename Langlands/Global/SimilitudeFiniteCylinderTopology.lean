import Langlands.Global.SimilitudeFiniteCylinderImage
import Langlands.Global.SimilitudeFiniteCongruenceProduct

/-! # Compact open cylinders of finite adelic similitudes -/

noncomputable section

open Filter Module Set Topology
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global

variable {B : Type} [Ring B] [Nontrivial B] [Algebra ℚ B] [Module.Finite ℚ B]
  (σ : AlgebraInvolution ℚ B)

local notation "V" => FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v
local notation "G" v:max => AlgebraInvolution.Points σ (K v)
local notation "K₁" Λ:max v:max =>
  AlgebraInvolution.orderCongruenceSubgroup (AlgebraInvolution.baseChange σ (K v))
    (localCompletedOrder Λ v) 1

/-- Use the specified local sets at the chosen places and the completed order
subgroups at every other place. -/
def finiteCylinderLevels (Λ : Subring B) (s : Finset V) (U : ∀ v : V, Set (G v))
    (v : V) : Set (G v) := by
  classical
  exact if v ∈ s then U v else (K₁ Λ v : Set (σ.baseChange (K v)).similitudes)

set_option maxHeartbeats 600000 in
/-- Replacing finitely many completed order subgroups by compact open local
sets gives a compact open finite adelic cylinder. -/
theorem isCompact_isOpen_finiteLocalCylinder (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG)
    (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (s : Finset V) (U : ∀ v : V, Set (G v))
    (hU : ∀ v ∈ s, IsCompact (U v) ∧ IsOpen (U v)) :
    IsCompact (σ.finiteLocalCylinder (σ.finiteCylinderLevels Λ s U)) ∧
      IsOpen (σ.finiteLocalCylinder (σ.finiteCylinderLevels Λ s U)) := by
  classical
  let base := σ.congruencePoints Λ 1
  let W := σ.finiteCylinderLevels Λ s U
  let C := σ.finiteLocalCylinder W
  have hbase := σ.isCompact_isOpen_congruencePoints Λ hfg hspan (N := 1) one_ne_zero
  obtain ⟨b, hb⟩ := exists_order_basis_span Λ hfg hspan
  have hmem (g : σ.FiniteAdelicPoints) :
      g ∈ base ↔ ∀ v : V, σ.finiteLocalMap v g ∈ K₁ Λ v :=
    σ.mem_congruencePoints_iff_local hb one_ne_zero g
  have hbaseOne : (1 : σ.FiniteAdelicPoints) ∈ base := (hmem 1).2 fun v =>
    (_root_.map_one (σ.finiteLocalMap v)).symm ▸ (K₁ Λ v).one_mem
  have hw (v : V) (hv : v ∈ s) : W v = U v := ite_eq_left hv
  let orderLevel (v : V) : Set (G v) := (K₁ Λ v : Set (σ.baseChange (K v)).similitudes)
  have hw' (v : V) (hv : v ∉ s) : W v = orderLevel v := ite_eq_right hv
  let J := ∀ v : s, G v
  let p (g : σ.FiniteAdelicPoints) : J := fun v => σ.finiteLocalMap v g
  let A : Set J := univ.pi fun v : s => U v
  have hAc : IsCompact A := isCompact_univ_pi fun v => (hU v v.property).1
  have hAo : IsOpen A := isOpen_set_pi finite_univ fun v _ => (hU v v.property).2
  have hp : Continuous p := continuous_pi fun v => (σ.finiteLocalMap v).continuous
  have hlift (a : J) : ∃ g : σ.FiniteAdelicPoints, p g = a ∧
      ∀ v, v ∉ s → σ.finiteLocalMap v g = 1 := by
    let a' (v : V) : G v := if hv : v ∈ s then a ⟨v, hv⟩ else 1
    obtain ⟨g, hg⟩ := σ.exists_finiteAdelicPoints_insert s a'
    refine ⟨g, funext fun v => ?_, fun v hv => (hg v).trans (ite_eq_right hv)⟩
    exact (hg v).trans ((ite_eq_left v.property).trans (dite_eq_left v.property))
  choose lift hlift hleft using hlift
  have hc (g : σ.FiniteAdelicPoints) : g ∈ C ↔ p g ∈ A ∧
      ∀ v, v ∉ s → σ.finiteLocalMap v g ∈ K₁ Λ v := by
    constructor
    · intro hg
      refine ⟨fun v _ => ?_, fun v hv => ?_⟩
      · exact (Set.ext_iff.mp (hw v v.property) _).1 (hg v)
      · exact (Set.ext_iff.mp (hw' v hv) _).1 (hg v)
    · rintro ⟨hg, hg'⟩ v
      by_cases hv : v ∈ s
      · exact (Set.ext_iff.mp (hw v hv) _).2 (hg ⟨v, hv⟩ (mem_univ _))
      · exact (Set.ext_iff.mp (hw' v hv) _).2 (hg' v hv)
  have hclosed (v : V) : IsClosed (W v) := by
    let : T2Space (G v) := σ.points_t2Space (K v)
    by_cases hv : v ∈ s
    · exact (hw v hv).symm ▸ (hU v hv).1.isClosed
    · have hcompact : IsCompact (orderLevel v) :=
        (σ.isCompact_isOpen_localCompletedOrderCongruence Λ hfg hspan one_ne_zero v).1
      exact (hw' v hv).symm ▸ hcompact.isClosed
  have hCc : IsClosed C := by
    have h := isClosed_iInter fun v => (hclosed v).preimage (σ.finiteLocalMap v).continuous
    convert h using 1
    ext g
    change (∀ v, σ.finiteLocalMap v g ∈ W v) ↔ _
    exact ⟨fun hg => mem_iInter.mpr fun v => hg v, fun hg v => mem_iInter.mp hg v⟩
  let N (a : J) : Set J := ⋂ v : s, (fun y : J => (a v)⁻¹ * y v) ⁻¹'
    (K₁ Λ v : Set (σ.baseChange (K v)).similitudes)
  have hN (a : J) : IsOpen (N a) :=
    isOpen_iInter_of_finite fun v =>
      (σ.isCompact_isOpen_localCompletedOrderCongruence Λ hfg hspan one_ne_zero v).2.preimage
        (continuous_const.mul (continuous_apply v))
  have haN (a : J) : a ∈ N a := by
    refine mem_iInter.mpr fun v => ?_
    change (a v)⁻¹ * a v ∈ K₁ Λ v
    exact (inv_mul_cancel (a v)).symm ▸ (K₁ Λ v).one_mem
  obtain ⟨t, -, ht⟩ := hAc.elim_nhds_subcover N fun a _ => (hN a).mem_nhds (haN a)
  let D : Set σ.FiniteAdelicPoints := ⋃ a : t, (fun y => lift a * y) '' base
  have hD : IsCompact D :=
    isCompact_iUnion fun a => hbase.1.image (continuous_const.mul continuous_id)
  refine ⟨hD.of_isClosed_subset hCc ?_, ?_⟩
  · intro g hg
    obtain ⟨ha, hout⟩ := (hc g).1 hg
    obtain ⟨a, hat, hgN⟩ := mem_iUnion₂.mp (ht ha)
    refine mem_iUnion.mpr ⟨⟨a, hat⟩, (lift a)⁻¹ * g, (hmem _).2 ?_, by simp⟩
    intro v
    have hmap : σ.finiteLocalMap v ((lift a)⁻¹ * g) =
        (σ.finiteLocalMap v (lift a))⁻¹ * σ.finiteLocalMap v g := by
      rw [_root_.map_mul (σ.finiteLocalMap v), _root_.map_inv (σ.finiteLocalMap v)]
    rw [hmap]
    by_cases hv : v ∈ s
    · rw [show σ.finiteLocalMap v (lift a) = a ⟨v, hv⟩ from congrFun (hlift a) ⟨v, hv⟩]
      exact mem_iInter.mp hgN ⟨v, hv⟩
    · rw [hleft a v hv, inv_one, one_mul]
      exact hout v hv
  · rw [isOpen_iff_mem_nhds]
    intro g hg
    have hbase' : (fun y : σ.FiniteAdelicPoints => g⁻¹ * y) ⁻¹' base ∈ 𝓝 g :=
      (hbase.2.preimage (continuous_const.mul continuous_id)).mem_nhds
        (show g⁻¹ * g ∈ base by simpa only [inv_mul_cancel] using hbaseOne)
    have hA' : p ⁻¹' A ∈ 𝓝 g := (hAo.preimage hp).mem_nhds ((hc g).1 hg).1
    refine Filter.mem_of_superset (inter_mem hbase' hA') fun y hy =>
      (hc y).2 ⟨hy.2, fun v hv => ?_⟩
    have hmul := (K₁ Λ v).mul_mem (((hc g).1 hg).2 v hv)
      ((hmem (g⁻¹ * y)).1 hy.1 v)
    have hmap : σ.finiteLocalMap v g * σ.finiteLocalMap v (g⁻¹ * y) =
        σ.finiteLocalMap v y := by
      rw [← _root_.map_mul (σ.finiteLocalMap v), mul_inv_cancel_left]
    exact hmap ▸ hmul

end Langlands.Shimura.AlgebraInvolution
