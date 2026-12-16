import Langlands.Global.TriangularGroupMeasure

/-! # Inversion and products for measures in triangular coordinates -/
noncomputable section
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Pointwise

namespace Langlands.Global.WeilSiegel

/-- Composing the left and right multiplication changes of variables on two
copies of the group isolates inversion on a single factor. -/
theorem invInvariant_of_biinvariant {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) [SigmaFinite μ]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] : μ.IsInvInvariant := by
  have h : MeasurePreserving (fun z : G × G => (z.2,z.1⁻¹)) (μ.prod μ) (μ.prod μ) := by
    convert (measurePreserving_mul_prod μ μ).comp (measurePreserving_mul_prod_inv μ μ) using 1
    ext1 ⟨x,y⟩
    simp
  constructor
  by_cases hμ : μ = 0
  · simp [hμ, inv_def]
  obtain ⟨n,hn⟩ := (exists_measure_inter_spanningSets_pos (μ := μ) univ).mpr
    (measure_univ_pos.mpr hμ)
  rw [univ_inter] at hn
  ext U hU
  have he := h.measure_preimage ((measurableSet_spanningSets μ n).prod hU).nullMeasurableSet
  have hset : (fun z : G × G => (z.2,z.1⁻¹)) ⁻¹' (spanningSets μ n ×ˢ U) =
      U⁻¹ ×ˢ spanningSets μ n := by ext z; exact and_comm
  rw [hset] at he
  rw [prod_prod,prod_prod,mul_comm (μ (spanningSets μ n))] at he
  rw [inv_apply]
  exact (ENNReal.mul_left_inj hn.ne' (measure_spanningSets_lt_top μ n).ne).mp he

section Pair
variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W]

/-- Pair the first coordinates and the second coordinates of two products. -/
def pairCoordinates (z : (X × Y) × (Z × W)) : (X × Z) × (Y × W) :=
  ((z.1.1,z.2.1),(z.1.2,z.2.2))

theorem measurePreserving_pairCoordinates (μ : Measure X) (ν : Measure Y) (ξ : Measure Z)
    (η : Measure W) [SFinite μ] [SFinite ν] [SFinite ξ] [SFinite η] :
    MeasurePreserving pairCoordinates ((μ.prod ν).prod (ξ.prod η))
      ((μ.prod ξ).prod (ν.prod η)) := by
  have hs := (measurePreserving_prodAssoc ξ ν η).comp
    ((measurePreserving_swap.prod (MeasurePreserving.id η)).comp
      ((measurePreserving_prodAssoc ν ξ η).symm MeasurableEquiv.prodAssoc))
  exact ((measurePreserving_prodAssoc μ ξ (ν.prod η)).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod hs).comp (measurePreserving_prodAssoc μ ν (ξ.prod η)))

end Pair

variable {N L P S N' L' P' S' : Type*}
    [MeasurableSpace N] [MeasurableSpace L] [MeasurableSpace P] [MeasurableSpace S]
    [MeasurableSpace N'] [MeasurableSpace L'] [MeasurableSpace P'] [MeasurableSpace S']
    (e : N ≃ᵐ (L × P × S)) (e' : N' ≃ᵐ (L' × P' × S'))
    (μ : Measure L) (ν : Measure P) (ξ : Measure S)
    (μ' : Measure L') (ν' : Measure P') (ξ' : Measure S')
    [SFinite μ] [SFinite ν] [SFinite ξ] [SFinite μ'] [SFinite ν'] [SFinite ξ']

/-- The measure in the paired chart is the product of the two chart measures. -/
theorem triangularGroupMeasure_prod :
    triangularGroupMeasure (triangularProductChart e e') (μ.prod μ') (ν.prod ν') (ξ.prod ξ') =
      (triangularGroupMeasure e μ ν ξ).prod (triangularGroupMeasure e' μ' ν' ξ') := by
  have h := ((MeasurePreserving.id (μ.prod μ')).prod
    (measurePreserving_pairCoordinates ν ξ ν' ξ')).comp
      (measurePreserving_pairCoordinates μ (ν.prod ξ) μ' (ν'.prod ξ'))
  unfold triangularGroupMeasure
  rw [← h.map_eq, Measure.map_map (triangularProductChart e e').symm.measurable h.measurable,
    map_prod_map _ _ e.symm.measurable e'.symm.measurable]
  rfl

section Cylinder
variable {G H K J E : Type*} [Group G] [Group H] [Group K] [Group J]
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableInv (G × H)]

/-- Inverting the first side of a cylinder does not change its mass when the
second side is cut out by a subgroup and the product is invariant under inversion. -/
theorem measure_inverted_cylinder (j : G →* K) (l : H →* J) (hj : Function.Injective j)
    (C : Subgroup J) (d : E → G) (V : Set E) (α : Measure G) (β : Measure H) [SFinite β]
    [(α.prod β).IsInvInvariant] :
    α.prod β (((fun z : G × H => j z.1) ⁻¹' ((fun x => (j (d x))⁻¹) '' V)) ∩
      ((fun z : G × H => l z.2) ⁻¹' (C : Set J))) = α (d '' V) * β (l ⁻¹' (C : Set J)) := by
  rw [← prod_prod,← measure_preimage_inv (α.prod β) ((d '' V) ×ˢ (l ⁻¹' (C : Set J)))]
  congr 1
  ext z
  change (∃ x ∈ V, (j (d x))⁻¹ = j z.1) ∧ l z.2 ∈ C ↔
    (∃ x ∈ V, d x = z.1⁻¹) ∧ l z.2⁻¹ ∈ C
  rw [map_inv l,Subgroup.inv_mem_iff]
  simp only [inv_eq_iff_eq_inv,← map_inv,hj.eq_iff]

end Cylinder
end Langlands.Global.WeilSiegel
