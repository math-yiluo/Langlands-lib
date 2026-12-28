import Langlands.Endoscopy.GlobalPacket.Exhaustion.PureFactors
import Mathlib.MeasureTheory.Integral.Pi

/-! # Computing separated integrals on elementary tensors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open CategoryTheory AlgebraicGeometry MeasureTheory InnerProductSpace
open scoped CategoryTheory.MonObj Classical InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe w

private theorem integrated_coeff {J : Type} [Group J] [MeasurableSpace J]
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {m : Measure J} {ρ : J →* (V →L[ℂ] V)} {f : J → ℂ} {B : V →L[ℂ] V}
    (h : Integrates m ρ f B) (x y : V) :
    ⟪x, B y⟫_ℂ = ∫ g, f g * ⟪x, ρ g y⟫_ℂ ∂m := by
  rw [(h y).2]
  simpa only [innerSL_apply_apply, inner_smul_right] using
    ((innerSL ℂ x).integral_comp_comm (h y).1).symm

section
variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {U : ∀ i, Subgroup (PlaceGroupPoints F G i)} {S T V : Finset (Place F)}
    {N : AdelicHaarFactors F G U S}
local notation "A" => AdelicGroupPoints F G
local notation "Gt" => PlaceGroupPoints F G

private theorem enlarge {f : A → ℂ} {u : ∀ i, Gt i → ℂ}
    (h : SeparatedTest N T f u) (hTV : T ⊆ V) : SeparatedTest N V f u := by
  refine ⟨fun i hi => h.1 i (mt (@hTV i) hi), fun g => ?_⟩
  rw [h.2]
  by_cases hV : ∀ i ∉ V, atPlace F G i g ∈ U i
  · rw [ite_eq_left hV]
    by_cases hT : ∀ i ∉ T, atPlace F G i g ∈ U i
    · rw [ite_eq_left hT]
      exact Finset.prod_subset hTV fun i _ hi => (h.1 i hi _).trans (ite_eq_left (hT i hi))
    · rw [ite_eq_right hT]
      push Not at hT
      obtain ⟨i, hi, hk⟩ := hT
      have hv : i ∈ V := by_contra fun hn => hk (hV i hn)
      exact (Finset.prod_eq_zero hv ((h.1 i hi _).trans (ite_eq_right hk))).symm
  · rw [ite_eq_right hV, ite_eq_right (fun hT => hV (fun i hi => hT i (mt (@hTV i) hi)))]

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


theorem pureFactors : PureFactorsStatement.{w} := by
  intro F _ _ G _ _ U S N P R ρ hπ hu T f u hf B L hB hL x y Z
  obtain ⟨E, hE⟩ := hu
  obtain ⟨X, hX⟩ := x.property
  obtain ⟨Y, hY⟩ := y.property
  let V := S ∪ T ∪ E ∪ X ∪ Y ∪ Z
  have hS : S ⊆ V := by unfold V; grind
  have hT : T ⊆ V := by unfold V; grind
  have hE' : E ⊆ V := by unfold V; grind
  have hx : ∀ i ∉ V, x.val i = P.unit i := fun i hi => hX i (by unfold V at hi; grind)
  have hy : ∀ i ∉ V, y.val i = P.unit i := fun i hi => hY i (by unfold V at hi; grind)
  refine ⟨V, Finset.subset_union_right, hx, hy, ?_⟩
  rw [integrated_coeff hB]
  simp_rw [fun i => integrated_coeff (hL i)]
  refine integrate_product N hS (fun i k => u i k * ⟪x.val i, ρ i k (y.val i)⟫_ℂ) _ ?_
  intro g
  rw [← smul_mul_assoc, (enlarge hf hT).2, R.action, R.pairing]
  split
  · rename_i h
    have hsub : Function.mulSupport (fun i => ⟪x.val i, (P.move g y).val i⟫_ℂ) ⊆ V := by
      intro i hi
      by_contra hn
      apply hi
      change ⟪x.val i, P.π i g (y.val i)⟫_ℂ = 1
      rw [hπ, hx i hn, hy i hn, hE i (mt (@hE' i) hn) _ (h i hn)]
      exact inner_self_eq_one_of_norm_eq_one (P.normalized i)
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub, Finset.prod_mul_distrib]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
    change ⟪x.val i, P.π i g (y.val i)⟫_ℂ = _
    rw [hπ]
  · rw [zero_mul]

end Langlands.Endoscopy.GlobalPacket.Exhaustion
