import Langlands.BaseChange.Unitary.SimilitudeSplitOrbitalProduct
import Langlands.Shimura.Unitary.SplitOrbitalBoxProduct
import Langlands.Analysis.Local.ProductHaarNormalization
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.TraceFormula.AdelicOrbitalSplit

/-! # Normalizing the complementary factor in an orbital product -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.KottwitzLocal
open scoped NNReal ENNReal

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

open private mem_twistedCentralizer_product from Langlands.TraceFormula.TwistedOrbitalProduct

private theorem tail_commutative {P J X : Type} [Group P] [Group J] [Group X]
    [TopologicalSpace P] [TopologicalSpace J] [TopologicalSpace X]
    (D : P × J ≃ₜ* X) (θ : P →* P) (θJ : J →* J) (Θ : X →* X)
    (h : ∀ p, Θ (D p) = D (θ p.1, θJ p.2)) (δ : X) (b : J) (hb : (D.symm δ).2 = b)
    (hc : ∀ c d : twistedCentralizer Θ δ, c * d = d * c) :
    ∀ c d : twistedCentralizer θJ b, c * d = d * c := by
  subst b
  let E (c : twistedCentralizer θJ (D.symm δ).2) : twistedCentralizer Θ δ :=
    ⟨D (1, c.val), (mem_twistedCentralizer_product D θ θJ Θ h δ _).mpr ⟨one_mem _, c.property⟩⟩
  intro c d
  have he : D (1, c.val) * D (1, d.val) = D (1, d.val) * D (1, c.val) :=
    congrArg Subtype.val (hc (E c) (E d))
  rw [← map_mul, ← map_mul, D.injective.eq_iff] at he
  exact Subtype.ext (congrArg Prod.snd he)

theorem similitudeSplitOrbitalProduct : SimilitudeSplitOrbitalProduct := by
  classical
  intro I _ H _ _ _ _ _ _ _ _ J X _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    D θ θJ Θ hθ hθJ hD δ a b hp hc U hU hθU hb hcos μ m μX _ _ hbox M _ _ ν hν B hB f
  let n := Fintype.card I
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let L := piCongrLeftContinuousMulEquiv (Y := H) e
  let D' := (prodCongrLeftContinuousMulEquiv (P := J) L).trans D
  let θ' := fun i => θ (e i)
  have hD' (p) : Θ (D' p) = D' (piTwist θ' p.1, θJ p.2) := by
    change Θ (D (L p.1, p.2)) = D (L (piTwist θ' p.1), θJ p.2)
    rw [hD]
    congr 2
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    change θ (e j) (L p.1 (e j)) = L (piTwist θ' p.1) (e j)
    rw [piCongrLeftContinuousMulEquiv_apply_apply, piCongrLeftContinuousMulEquiv_apply_apply]
    rfl
  have hp' : D'.symm δ = (fun i => a (e i), b) := by
    change (L.symm (D.symm δ).1, (D.symm δ).2) = _
    rw [hp]
    rfl
  let μ' := fun i => μ (e i)
  let _ (i) : (μ' i).IsHaarMeasure := (m (e i)).haar
  obtain ⟨μJ, hJ, hJr, hJi, hmap⟩ := productHaarNormalization D' (Measure.pi μ') μX
    inferInstance inferInstance inferInstance
  have hvol : μJ (U : Set J) = 1 := by
    choose K hk hn using fun i => exists_compact_mem_nhds (1 : H i)
    let K' := fun i => K (e i)
    have he := hbox K (fun i => (hk i).measurableSet)
    let W := Set.univ.pi K' ×ˢ (U : Set J)
    have hpre : {x | (∀ i, (D.symm x).1 i ∈ K i) ∧ (D.symm x).2 ∈ U} = D'.symm ⁻¹' W := by
      ext x
      change ((∀ i, (D.symm x).1 i ∈ K i) ∧ (D.symm x).2 ∈ U) ↔
        ((∀ i ∈ Set.univ, (D.symm x).1 (e i) ∈ K (e i)) ∧ (D.symm x).2 ∈ U)
      simp only [Set.mem_univ, forall_const, e.surjective.forall]
    have hW : MeasurableSet W := (MeasurableSet.pi Set.countable_univ
      (fun i _ => (hk (e i)).measurableSet)).prod U.isOpen.measurableSet
    rw [hpre, ← Measure.map_apply (show Measurable (D'.symm : _ → _) from
      D'.symm.continuous.measurable) hW, ← hmap,
      show Measure.map D'.symm (Measure.map D' ((Measure.pi μ').prod μJ)) =
        (Measure.pi μ').prod μJ from MeasurableEquiv.map_symm_map D'.toHomeomorph.toMeasurableEquiv] at he
    change (Measure.pi μ').prod μJ (Set.univ.pi K' ×ˢ (U : Set J)) = _ at he
    rw [Measure.prod_prod, Measure.pi_pi, Fintype.prod_equiv e _ (fun i => μ i (K i)) (fun _ => rfl)] at he
    let _ (i) : (μ i).IsHaarMeasure := (m i).haar
    have h0 : ∏ i, μ i (K i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      (measure_pos_of_mem_nhds (μ i) (hn i)).ne'
    have ht : ∏ i, μ i (K i) ≠ ∞ := ENNReal.prod_ne_top fun i _ => (hk i).measure_lt_top.ne
    exact (ENNReal.mul_right_inj h0 ht).mp (he.trans (mul_one _).symm)
  have hC := isClosed_twistedCentralizer θJ hθJ b
  let : LocallyCompactSpace (twistedCentralizer θJ b) := hC.locallyCompactSpace
  let : SecondCountableTopology (twistedCentralizer θJ b) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let mJ : Measure (twistedCentralizer θJ b) := Measure.haar
  let : mJ.IsMulRightInvariant := by
    constructor
    intro x
    have h := tail_commutative D (piTwist θ) θJ Θ hD δ b (congrArg Prod.snd hp) hc
    rw [show (· * x) = (x * ·) from funext (fun y => h y x)]
    exact Measure.IsMulLeftInvariant.map_mul_left_eq_self x
  obtain ⟨νJ, hνJ⟩ := compatibleMeasureExists _ hC μJ mJ
  let mC := fun i => (m (e i)).centralizer (a (e i))
  let _ (i) : (mC i).IsMulRightInvariant := (m (e i)).centralizerRightInvariant _
  let _ (i) : (mC i).IsHaarMeasure := (m (e i)).centralizerHaar _
  have h := massWeightedTwistedOrbitalIntegral_splitValueBox D' θ' (fun i => hθ (e i)) θJ hθJ Θ hD'
    δ _ hp' hc μ' mC (fun i => (m (e i)).quotient (a (e i))) (fun i => (m (e i)).compatible _)
    μJ U hU hθU hb mJ νJ hνJ hcos M 1 μX (by rw [one_smul, hmap]) ν hν
    (fun i => B (e i)) (fun i => hB (e i)) (fun i => f (e i))
  have hset : splitCentralizerValueBox D' Θ δ (fun i => B (e i)) (U : Set J) =
      {c | (∀ i, (D.symm c.val).1 i ∈ B i) ∧ (D.symm c.val).2 ∈ U} := by
    ext c
    refine and_congr ?_ Iff.rfl
    symm
    apply e.surjective.forall
  have hfun : splitProductFunction D' (fun i => f (e i)) (U : Set J) =
      fun x => (∏ i, f i ((D.symm x).1 i)) * (U : Set J).indicator (fun _ => (1 : ℂ)) (D.symm x).2 := by
    funext x
    exact congrArg (· * (U : Set J).indicator (fun _ => (1 : ℂ)) (D.symm x).2)
      (Fintype.prod_equiv e _ (fun i => f i ((D.symm x).1 i)) (fun _ => rfl))
  unfold massWeightedTwistedOrbitalIntegral at h
  rw [hset, hfun, hvol, ENNReal.toReal_one] at h
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, mul_one] at h
  exact h.trans (congrArg₂ (· * ·) (Fintype.prod_equiv e _ _ (fun _ => rfl))
    (Fintype.prod_equiv e _ _ (fun _ => rfl)))

end Langlands.BaseChange.Unitary
