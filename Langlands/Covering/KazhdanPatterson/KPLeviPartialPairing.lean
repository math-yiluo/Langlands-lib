import Langlands.Covering.KazhdanPatterson.KPLeviSlicePullback

/-! # Partial pairings in a product of block quotients -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Function Langlands.Analysis Global
open scoped _root_.InnerProductSpace
open private eq_zero_of_inner_l2SeparatedProduct_eq_zero from
  Langlands.Analysis.FiniteProductL2SliceSeparation

variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]

/-- Contract a product vector against the given factors in all variables except `i`. -/
def partialBlockPairing (v : ∀ i, Lp ℂ 2 (μ i)) (i : I) :
    Lp ℂ 2 (Measure.pi μ) →L[ℂ] Lp ℂ 2 (μ i) :=
  ((l2SeparatedProduct μ).toContinuousLinearMap v i).adjoint

theorem partialBlockPairing_inner (v : ∀ i, Lp ℂ 2 (μ i)) (i : I)
    (f : Lp ℂ 2 (Measure.pi μ)) (w : Lp ℂ 2 (μ i)) :
    ⟪partialBlockPairing μ v i f,w⟫_ℂ = ⟪f,l2SeparatedProduct μ (update v i w)⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

private theorem exists_irreducible_pairing {G E : Type} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : Representation ℂ G E) (x : E) (hx : x ∈ discretePart ρ)
    (hne : x ≠ 0) : ∃ (W : Submodule ℂ E) (w : E),
      IsIrreducibleSubrepresentation ρ W ∧ w ∈ W ∧ ⟪x,w⟫_ℂ ≠ 0 := by
  by_contra hh
  have hle : discretePart ρ ≤ (innerSL ℂ x).ker := by
    refine discretePart_le_of_forall_le _ (innerSL ℂ x).isClosed_ker ?_
    intro W hW w hw
    exact Classical.byContradiction fun h => hh ⟨W,w,hW,hw,h⟩
  exact hne (inner_self_eq_zero.mp (show ⟪x,x⟫_ℂ = 0 from hle hx))

/-- Contracting against arbitrary complementary factors suffices to detect an
irreducible summand in each variable of a nonzero product-space vector. -/
theorem pairing_of_discrete_partialBlockPairing {G : I → Type} [∀ i, Group (G i)]
    (ρ : ∀ i, Representation ℂ (G i) (Lp ℂ 2 (μ i))) {f : Lp ℂ 2 (Measure.pi μ)}
    (h : ∀ i v, partialBlockPairing μ v i f ∈ discretePart (ρ i)) (hne : f ≠ 0) :
    ∃ (W : ∀ i, Submodule ℂ (Lp ℂ 2 (μ i))) (v : ∀ i, Lp ℂ 2 (μ i)),
      (∀ i, IsIrreducibleSubrepresentation (ρ i) (W i)) ∧ (∀ i, v i ∈ W i) ∧
      ⟪f,l2SeparatedProduct μ v⟫_ℂ ≠ 0 := by
  have hpair (s : Finset I) : ∃ v, ⟪f,l2SeparatedProduct μ v⟫_ℂ ≠ 0 ∧
      ∀ i ∈ s, ∃ W, IsIrreducibleSubrepresentation (ρ i) W ∧ v i ∈ W := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨v,hv⟩ := not_forall.mp (mt (eq_zero_of_inner_l2SeparatedProduct_eq_zero μ f) hne)
      exact ⟨v,hv,fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    | @insert i s hi ih =>
      obtain ⟨v,hv,hvs⟩ := ih
      have hx : partialBlockPairing μ v i f ≠ 0 := by
        intro he
        apply hv
        simpa only [he,inner_zero_left,update_eq_self] using
          (partialBlockPairing_inner μ v i f (v i)).symm
      obtain ⟨W,w,hW,hw,hn⟩ := exists_irreducible_pairing _ _ (h i v) hx
      rw [partialBlockPairing_inner] at hn
      refine ⟨update v i w,hn,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨W,hW,by rwa [update_self]⟩
      rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      exact hvs j hj
  obtain ⟨v,hv,hvs⟩ := hpair Finset.univ
  choose W hW hw using fun i => hvs i (Finset.mem_univ i)
  exact ⟨W,v,hW,hw,hv⟩

namespace BlockQuotientMeasure
variable {k : ℕ} {G : Fin k → Type} [∀ i, Group (G i)] {Δ : ∀ i, Subgroup (G i)}
  [∀ i, MeasurableSpace (LeftCosetSpace (Δ i))] (D : ∀ i, BlockQuotientMeasure (Δ i))
local notation "νD" => fun i => (D i).ν
local notation "π" => fun i => blockQuotientL2Action (D i).ν (D i).hν

/-- Right translation in a single block passes through partial pairing. -/
theorem partialBlockPairing_translate (v : ∀ i, Lp ℂ 2 (D i).ν) (i : Fin k) (g : G i)
    (f : Lp ℂ 2 (Measure.pi νD)) :
    letI : ∀ i, IsFiniteMeasure (D i).ν := fun i => (D i).hfin
    partialBlockPairing νD v i (translate D (Pi.mulSingle i g) f) =
      (π) i g (partialBlockPairing νD v i f) := by
  let : ∀ i, IsFiniteMeasure (D i).ν := fun i => (D i).hfin
  apply ext_inner_right ℂ
  intro w
  obtain ⟨w,rfl⟩ := (show Function.Surjective ((π) i g) from
    fun w => ⟨(π) i g⁻¹ w,map_map_inv ((π) i) g w⟩) w
  have ht : translate D (Pi.mulSingle i g) (l2SeparatedProduct νD (update v i w)) =
      l2SeparatedProduct νD (update v i ((π) i g w)) := by
    unfold translate
    rw [blockL2Transport_product]
    congr 1
    funext j
    change (π) j (Pi.mulSingle i g j) (update v i w j) = _
    by_cases hj : j = i
    · subst j
      rw [Pi.mulSingle_eq_same,update_self,update_self]
    rw [Pi.mulSingle_eq_of_ne hj,update_of_ne hj,update_of_ne hj,map_one]
    rfl
  rw [partialBlockPairing_inner,← ht,LinearIsometry.inner_map_map,blockQuotientL2Action_inner,
    partialBlockPairing_inner]

end BlockQuotientMeasure
end Langlands.KazhdanPatterson
