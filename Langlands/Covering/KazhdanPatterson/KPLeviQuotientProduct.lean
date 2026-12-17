import Langlands.Covering.KazhdanPatterson.KPLeviPowerSection

/-! # Multiplying representatives from different covered block quotients -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Langlands.KazhdanPatterson
open Global Global.LeftCosetSpace

variable {I M : Type} [Fintype I] [Group M]

/-- A product in a fixed enumeration of the blocks. The factors need not commute. -/
def blockOrderedProduct (x : I → M) : M := (Finset.univ.toList.map x).prod

theorem blockOrderedProduct_mul (x y : I → M)
    (h : ∀ i j, i ≠ j → Commute (y i) (x j)) :
    blockOrderedProduct (fun i => x i * y i) = blockOrderedProduct x * blockOrderedProduct y := by
  suffices ∀ l : List I, l.Nodup → (l.map fun i => x i * y i).prod =
      (l.map x).prod * (l.map y).prod from this _ (Finset.nodup_toList Finset.univ)
  intro l hl
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hc : Commute (y i) (l.map x).prod := by
      apply Commute.list_prod_right
      intro z hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
      exact h i j (fun e => hi (e ▸ hj))
    simp only [List.map_cons, List.prod_cons, ih hl, mul_assoc]
    rw [← mul_assoc (y i), hc.eq, mul_assoc]

theorem blockOrderedProduct_mem {Λ : Subgroup M} {x : I → M} (hx : ∀ i, x i ∈ Λ) :
    blockOrderedProduct x ∈ Λ := by
  apply Λ.list_prod_mem
  intro y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  exact hx i

theorem map_blockOrderedProduct {H : Type} [Group H] (φ : M →* H) (x : I → M) :
    φ (blockOrderedProduct x) = blockOrderedProduct (fun i => φ (x i)) := by
  simp only [blockOrderedProduct, map_list_prod, List.map_map, Function.comp_def]

theorem blockOrderedProduct_single [DecidableEq I] {H : I → Type} [∀ i, Group (H i)]
    (p : ∀ i, H i) : blockOrderedProduct (fun i => Pi.mulSingle i (p i)) = p := by
  funext i
  unfold blockOrderedProduct
  rw [Pi.list_prod_apply, List.map_map, List.prod_map_eq_pow_single i,
    List.nodup_iff_count_eq_one.mp (Finset.nodup_toList Finset.univ) i (by simp), pow_one]
  · exact Pi.mulSingle_eq_same ..
  · intro j hji _
    exact Pi.mulSingle_eq_of_ne hji.symm _

theorem measurable_blockOrderedProduct [MeasurableSpace M] [MeasurableMul₂ M]
    {X : Type} [MeasurableSpace X] {f : I → X → M} (hf : ∀ i, Measurable (f i)) :
    Measurable fun x => blockOrderedProduct (fun i => f i x) := by
  have h : ∀ l : List I, Measurable fun x => (l.map (fun i => f i x)).prod := by
    intro l
    induction l with
    | nil => exact measurable_const
    | cons i l ih => exact (hf i).mul ih
  exact h _

namespace PowerAdaptedSection
variable {G : I → Type} [∀ i, Group (G i)] {Γ N : ∀ i, Subgroup (G i)}
  [∀ i, MeasurableSpace (G i)] [∀ i, MeasurableSpace (LeftCosetSpace (Γ i))]
  (s : ∀ i, PowerAdaptedSection (Γ i) (N i)) (j : ∀ i, G i →* M) (Λ : Subgroup M)

/-- Pass the ordered product of representatives to the target quotient. -/
def quotientProduct (x : ∀ i, LeftCosetSpace (Γ i)) : LeftCosetSpace Λ :=
  LeftCosetSpace.mk Λ (blockOrderedProduct fun i => j i ((s i).rep (x i)))

theorem measurable_quotientProduct [MeasurableSpace M] [MeasurableMul₂ M]
    [MeasurableSpace (LeftCosetSpace Λ)] (hj : ∀ i, Measurable (j i))
    (hΛ : Measurable (LeftCosetSpace.mk Λ)) : Measurable (quotientProduct s j Λ) :=
  hΛ.comp (measurable_blockOrderedProduct (fun i =>
    (hj i).comp ((s i).measurable.comp (measurable_pi_apply i))))

/-- Translation discrepancies can be moved to the left across all other
blocks, and the translating tuple can be moved to the right. -/
theorem quotientProduct_translate [DecidableEq I] (α : (∀ i, N i) →* M)
    (hα : ∀ i (p : N i), α (Pi.mulSingle i p) = j i p.val)
    (hc : ∀ i k, i ≠ k → ∀ a ∈ N i, ∀ b, Commute (j i a) (j k b))
    (hΓ : ∀ i, ∀ a ∈ Γ i ⊓ N i, j i a ∈ Λ)
    (p : ∀ i, N i) (x : ∀ i, LeftCosetSpace (Γ i)) :
    quotientProduct s j Λ (fun i => rightTranslate (Γ i) (p i).val (x i)) =
      rightTranslate Λ (α p) (quotientProduct s j Λ x) := by
  choose a ha he using fun i => (s i).translate (x i) (p i)
  let u := fun i => j i ((s i).rep (x i))
  let v := fun i => j i (p i).val
  let w := fun i => j i (a i)
  have hp : blockOrderedProduct v = α p := by
    have h := map_blockOrderedProduct α (fun i => Pi.mulSingle i (p i))
    rw [blockOrderedProduct_single] at h
    simp only [hα] at h
    exact h.symm
  have hprod : blockOrderedProduct (fun i => j i ((s i).rep (rightTranslate (Γ i) (p i).val (x i)))) =
      blockOrderedProduct w * (blockOrderedProduct u * α p) := by
    simp only [he, map_mul]
    rw [blockOrderedProduct_mul w (fun i => j i ((s i).rep (x i)) * j i (p i).val) (by
      intro i k hik
      exact ((hc k i hik.symm _ (ha k).2 _).symm).mul_left
        ((hc k i hik.symm _ (ha k).2 _).symm)),
      blockOrderedProduct_mul u v (fun i k hik => hc i k hik _ (p i).property _), hp]
  unfold quotientProduct
  rw [hprod, rightTranslate_mk]
  exact mk_subgroup_mul Λ ⟨_,blockOrderedProduct_mem (fun i => hΓ i _ (ha i))⟩ _

end PowerAdaptedSection
end Langlands.KazhdanPatterson
