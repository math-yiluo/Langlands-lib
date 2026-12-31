import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceTrace
import Mathlib.MeasureTheory.Integral.Pi

/-! # Extracting continuous infinite-place tables with finite dual weights -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical BoundedContinuousFunction ComplexConjugate
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeData Langlands.TraceFormula

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe u
namespace SliceTrace

private theorem dual {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] (m : Measure G) [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]
    (f : G → ℂ) (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ z : G →ᵇ ℂ, (∃ x, f x ≠ 0) → (∫ x, f x * z x ∂m) = 1 := by
  let a : ℂ := ∫ x, f x * conj (f x) ∂m
  refine ⟨ofCompactSupport (fun x => conj (f x) / a) ((Complex.continuous_conj.comp hf).div_const a)
    (hc.comp_left (g := fun z => conj z / a) (by simp)), ?_⟩
  rintro ⟨x, hx⟩
  have h : Continuous (fun y => ‖f y‖ ^ 2) := hf.norm.pow 2
  have hi : Integrable (fun y => ‖f y‖ ^ 2) m := h.integrable_of_hasCompactSupport
    (hc.comp_left (g := fun z => ‖z‖ ^ 2) (by simp))
  have hp := integral_pos_of_integrable_nonneg_nonzero h hi (fun y => sq_nonneg _)
    (x := x) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have ha : a ≠ 0 := by
    unfold a
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal]
    exact_mod_cast hp.ne'
  change (∫ y, f y * (conj (f y) / a) ∂m) = 1
  simp only [← mul_div_assoc, integral_div]
  exact div_self ha

private theorem pair {G V : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [SeminormedAddCommGroup V] [NormedSpace ℂ V] (m : Measure G) (f : V →ₗ[ℂ] (G → ℂ))
    (hi : ∀ b, Integrable (f b) m) (hn : ∀ b, (∫ x, ‖f b x‖ ∂m) = ‖b‖)
    (φ : G → ℂ) (hc : Continuous φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) :
    ∃ t : V →L[ℂ] ℂ, ∀ b, t b = ∫ x, f b x * φ x ∂m := by
  have hi' (b : V) := (hi b).mul_bdd hc.aestronglyMeasurable (Eventually.of_forall hC)
  let L : V →ₗ[ℂ] ℂ := {
    toFun b := ∫ x, f b x * φ x ∂m
    map_add' b c := by simp only [map_add, Pi.add_apply, add_mul, integral_add (hi' b) (hi' c)]
    map_smul' c b := by simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_assoc, integral_const_mul] }
  have h (b : V) : ‖L b‖ ≤ C * ‖b‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← hn b, ← integral_const_mul]
    refine integral_mono (hi' b).norm ((hi b).norm.const_mul C) (fun x => ?_)
    simp only [norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
  exact ⟨L.mkContinuous C h, fun _ => rfl⟩

section
variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {U : ∀ i, Subgroup (PlaceGroupPoints F G i)} {S T V : Finset (Place F)}
    {N : AdelicHaarFactors F G U S}
local notation "A" => AdelicGroupPoints F G
local notation "Gt" => PlaceGroupPoints F G

private theorem integrate_product (N : AdelicHaarFactors F G U S) (hSV : S ⊆ V)
    (a : ∀ i, Gt i → ℂ) (b : A → ℂ)
    (hb : ∀ g, N.scalar • b g = if ∀ i ∉ V, atPlace F G i g ∈ U i then
      ∏ i ∈ V, a i (atPlace F G i g) else 0) :
    (∫ g, b g ∂Measure.haar) = ∏ i ∈ V, ∫ k, a i k ∂N.localMeasure i := by
  let e := V.equivFin.symm
  let D := finiteSetDecompositionFin F G V e
  let W : Set (awayKernel F G V) := awayUnitSubgroup (T := V) U
  have hm : MeasurableSet W := (awayUnitOpenSubgroup U (N.away_unit_open V)).isClosed.measurableSet
  have hW : (∫ x, W.indicator (fun _ => (1 : ℂ)) x ∂N.tailMeasure hSV) = 1 := by
    rw [integral_indicator hm, setIntegral_const, Measure.real, show N.tailMeasure hSV W = 1 from
      N.tailMeasure_unit hSV]
    simp
  let c := fun x : ∀ j : Fin V.card, Gt (e j) => ∏ j, a (e j) (x j)
  have hpoint : ∀ p : (∀ j : Fin V.card, Gt (e j)) × awayKernel F G V,
      (N.scalar : ℝ) • b (D p) = c p.1 * W.indicator (fun _ => (1 : ℂ)) p.2 := by
    intro p
    change N.scalar • b (D p) = _
    have hi : (∀ i ∉ V, atPlace F G i (D p) ∈ U i) ↔ p.2 ∈ W := by
      rw [show W = (awayUnitSubgroup (T := V) U : Set (awayKernel F G V)) from rfl]
      change _ ↔ p.2 ∈ awayUnitSubgroup (T := V) U
      rw [mem_awayUnitSubgroup]
      exact forall_congr' fun i => forall_congr' fun h => by
        rw [show atPlace F G i (D p) = atPlace F G i p.2.val from
          atPlace_finiteSetDecompositionFin_of_not_mem F G V e p h]
    rw [hb, if_congr hi rfl rfl, Set.indicator]
    split
    · rw [mul_one, ← V.prod_attach]
      refine (e.prod_comp (fun i : V => a i (atPlace F G i (D p)))).symm.trans ?_
      exact Finset.prod_congr rfl fun j _ => congrArg (a (e j))
        (atPlace_finiteSetDecompositionFin_of_mem F G V e p j)
    · rw [mul_zero]
  have hD : MeasurableEmbedding D := D.toHomeomorph.measurableEmbedding
  rw [N.ambient_eq_smul hSV e, integral_smul_nnreal_measure, splitProductMeasure,
    hD.integral_map]
  change (N.scalar : ℝ) • (∫ p, b (D p) ∂_) = _
  rw [← integral_smul]
  simp_rw [hpoint]
  rw [integral_prod_mul, hW, mul_one]
  unfold c
  rw [integral_fintype_prod_eq_prod (fun j => a (e j)), ← V.prod_attach]
  exact e.prod_comp (fun i : V => ∫ k, a i k ∂N.localMeasure i)

end

section
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F} {σ : Symmetries F X.G}

private theorem regular (hx : X.D.X = ⊥) (i : Place F) {v : PlaceGroupPoints F X.G i → ℂ}
    (hv : v ∈ X.D.localTests σ i) : Continuous v ∧ HasCompactSupport v := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f, y, rfl⟩ := h
    refine ⟨f.property.1.1.1.comp ((continuous_ofPlace F X.G i).mul continuous_const), ?_⟩
    obtain ⟨C, hC, h⟩ := f.property.1.2.1
    have hproj : Continuous (fun x => atPlace F X.G i (x * y.val⁻¹)) :=
      (atPlace F X.G i).continuous.comp (continuous_id.mul continuous_const)
    apply HasCompactSupport.of_support_subset_isCompact (hC.image hproj)
    intro x he
    obtain ⟨q, hq, z, hz⟩ := h _ he
    rw [show z.val = 1 from Subgroup.mem_bot.mp (hx.le z.property), mul_one] at hz
    exact ⟨q, hq, by simp only [hz, mul_inv_cancel_right, atPlace_ofPlace_same]⟩
  | zero => exact ⟨continuous_const, .zero⟩
  | add _ _ _ _ h k => exact ⟨h.1.add k.1, h.2.add k.2⟩
  | smul c _ _ h => exact ⟨continuous_const.smul h.1, h.2.comp_left (smul_zero c)⟩

variable [LocallyOfFiniteType X.G.X.hom] {S₀ : Finset (FinitePlace F)}
    (N : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces S₀))
    (A : SliceFamily X σ S₀) (j : A.J)
local notation "Gv" => PlaceGroupPoints F X.G

private theorem nonzero {b : A.V j} (hb : b ∈ A.W j)
    {u : ∀ i : NumberField.InfinitePlace F, X.D.localTests σ (.inl i)}
    (h : SeparatedTest N (slicePlaces (A.S j)) (A.test j b).val
      (sliceFactors X σ (A.S j) u (A.v j))) (p : FinitePlace F) (hp : p ∈ A.S j) :
    ∃ x, (A.v j p).val x ≠ 0 := by
  by_contra! hz
  apply (A.separated j b hb).1
  apply Subtype.ext
  funext x
  have he : N.scalar • (A.test j b).val x = 0 := by
    rw [h.2]
    split
    · apply Finset.prod_eq_zero (show Sum.inr p ∈ slicePlaces (A.S j) by simpa [slicePlaces])
      simp [sliceFactors, hp, hz]
    · rfl
  rw [NNReal.smul_def, Complex.real_smul] at he
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast (show (N.scalar : ℝ) ≠ 0 from
    (show 0 < (N.scalar : ℝ) from N.scalar_pos).ne'))

private theorem functional [IsAffineHom X.G.X.hom] (D : HeckeDiscrete X)
    (z : ∀ i, Gv i →ᵇ ℂ) :
    ∃ t : A.V j →L[ℂ] ℂ, ∀ b, t b = ∫ g, (A.test j b).val g *
      (∏ i ∈ slicePlaces (A.S j), z i (atPlace F X.G i g)) ∂Measure.haar := by
  refine pair Measure.haar ((X.D.symmetric σ).subtype.comp (A.test j))
    (fun b => D.test ⟨_, (A.test j b).property.1⟩) (A.norm j)
    (fun g => ∏ i ∈ slicePlaces (A.S j), z i (atPlace F X.G i g)) ?_
    (∏ i ∈ slicePlaces (A.S j), ‖z i‖) ?_
  · exact continuous_finsetProd _ (fun i _ => (z i).continuous.comp (atPlace F X.G i).continuous)
  · intro x
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (z i).norm_coe_le_norm _)

end
end SliceTrace

open SliceTrace in
theorem sliceTrace : SliceTraceStatement.{u} := by
  intro F _ _ X _ _ D S₀ N σ A j I φ
  have hv (p : FinitePlace F) := regular D.central (.inr p) (A.v j p).property
  choose z hz using fun p => dual (N.localMeasure (.inr p)) (A.v j p).val (hv p).1 (hv p).2
  let ψ (k : I) : ∀ i, PlaceGroupPoints F X.G i →ᵇ ℂ
    | .inl i => φ k i
    | .inr p => z p
  choose t ht using fun k => functional A j D (ψ k)
  refine ⟨ContinuousLinearMap.pi t, ?_⟩
  intro b hb u h k
  change t k b = _
  rw [ht k b]
  let a := sliceFactors X σ (A.S j) u (A.v j)
  have hsub : slicePlaces S₀ ⊆ slicePlaces (A.S j) := by
    rintro (i | p) hp
    · simp [slicePlaces]
    · simpa [slicePlaces] using A.large j (show p ∈ S₀ by simpa [slicePlaces] using hp)
  rw [integrate_product N hsub (fun i x => a i x * ψ k i x) _ (by
    intro g
    rw [← smul_mul_assoc, h.2]
    split
    · rw [Finset.prod_mul_distrib]
    · rw [zero_mul])]
  rw [slicePlaces, Finset.prod_disjSum]
  have hfin : (∏ p ∈ A.S j, ∫ x, a (.inr p) x * ψ k (.inr p) x ∂N.localMeasure (.inr p)) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    simp only [a, sliceFactors, hp, ↓reduceIte, ψ]
    exact hz p (nonzero N A j hb h p hp)
  rw [hfin, mul_one]
  rfl

end Langlands.Endoscopy.GlobalPacket.Exhaustion
