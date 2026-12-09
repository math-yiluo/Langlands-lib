import Langlands.Global.RankinSelberg.AdelicSchwartzMellinProduct
import Langlands.BaseChange.CompactJacquetLeviSlopeChart
import Langlands.BaseChange.OrdinaryWeylHaarLocalPushforwards
import Langlands.BaseChange.OrdinaryWeylIntegralDecomposition

/-! # The Weyl integral on one Levi slope region -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands MeasurableSpace MeasureTheory MeasureTheory.Measure
  QuotientIntegration Set
open scoped ENNReal NNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v w

section ProductMeasure

variable {ι : Type w} [Fintype ι] {Q : ι → Type u} {A : ι → Type v}
  [∀ i, MeasurableSpace (Q i)] [∀ i, MeasurableSpace (A i)]

private def piPairEquiv :
    (∀ i, Q i × A i) ≃ᵐ ((∀ i, Q i) × (∀ i, A i)) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i))
  measurable_invFun := measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)

private theorem measurePreserving_piPairEquiv (ν : ∀ i, Measure (Q i))
    (τ : ∀ i, Measure (A i)) [∀ i, SigmaFinite (ν i)] [∀ i, SigmaFinite (τ i)] :
    MeasurePreserving (piPairEquiv (Q := Q) (A := A)) (Measure.pi fun i => (ν i).prod (τ i))
      ((Measure.pi ν).prod (Measure.pi τ)) := by
  let e := piPairEquiv (Q := Q) (A := A)
  refine ⟨e.measurable, (FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
    ((FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn).prod
      (FiniteSpanningSetsIn.pi fun i => (τ i).toFiniteSpanningSetsIn)) ?_).symm⟩
  · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
    · exact (FiniteSpanningSetsIn.pi (fun i => (ν i).toFiniteSpanningSetsIn)).isCountablySpanning
    · exact (FiniteSpanningSetsIn.pi (fun i => (τ i).toFiniteSpanningSetsIn)).isCountablySpanning
  · rintro _ ⟨s, ⟨s, _, rfl⟩, ⟨_, ⟨t, _, rfl⟩, rfl⟩⟩
    have hr : e ⁻¹' (univ.pi s ×ˢ univ.pi t) = univ.pi fun i => s i ×ˢ t i := by
      ext z
      simp [e, piPairEquiv, mem_pi, forall_and]
    rw [e.map_apply, hr]
    simp_rw [Measure.pi_pi, Measure.prod_prod, Measure.pi_pi, Finset.prod_mul_distrib]

end ProductMeasure

private theorem pi_withDensity_fin {k : ℕ} {A : Fin k → Type u}
    [∀ i, MeasurableSpace (A i)] (τ : ∀ i, Measure (A i)) [∀ i, SigmaFinite (τ i)]
    (w : ∀ i, A i → ℝ≥0) (hw : ∀ i, Measurable (w i)) :
    Measure.pi (fun i => (τ i).withDensity fun t => (w i t : ℝ≥0∞)) =
      (Measure.pi τ).withDensity (fun t => (∏ i, w i (t i) : ℝ≥0)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hr : (Measure.pi τ).restrict (univ.pi s) =
      Measure.pi (fun i => (τ i).restrict (s i)) := by
    symm
    refine Measure.pi_eq fun t ht => ?_
    rw [Measure.restrict_apply (.univ_pi ht), ← Set.pi_inter_distrib, Measure.pi_pi]
    simp_rw [Measure.restrict_apply (ht _)]
  rw [withDensity_apply _ (.univ_pi hs), hr]
  simp_rw [ENNReal.ofNNReal_finsetProd]
  rw [Langlands.Global.RankinSelbergGlobal.AdelicSchwartzMellin.lintegral_fin_prod_eq_prod _ (fun i => (hw i).coe_nnreal_ennreal)]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

section Levi

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {B : BlockShape n}

/-- The torus coordinates whose assembled Levi point belongs to the ambient-regular chamber. -/
def blockWeylTorusChamber (Ts : ∀ i : Fin B.length, WeylTorus F (B.size i)) :
    Set (∀ i, (Ts i).regularPoints) :=
  {t | (fun i => (t i).val.val) ∈ compactJacquetRegularLeviChamber B}

variable [∀ i : Fin B.length, MeasurableSpace (GeneralLinear (B.size i) F)]
  [∀ i : Fin B.length, BorelSpace (GeneralLinear (B.size i) F)]
  (Ts : ∀ i : Fin B.length, WeylTorus F (B.size i))

theorem measurableSet_blockWeylTorusChamber : MeasurableSet (blockWeylTorusChamber Ts) := by
  let _ (i : Fin B.length) : SecondCountableTopology (GeneralLinear (B.size i) F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F (B.size i)
  exact (isOpen_compactJacquetRegularLeviChamber B).measurableSet.preimage
    (measurable_pi_iff.mpr fun i => measurable_subtype_coe.comp
      (measurable_subtype_coe.comp (measurable_pi_apply i)))

/-- The product Weyl map written with separate quotient and torus coordinates. -/
def blockWeylOrbit (q : ∀ i, LeftQuotient (Ts i).val) (t : ∀ i, (Ts i).regularPoints) :
    B.Levi F :=
  fun i => (Ts i).ordinaryOrbitMap (q i, t i)

theorem measurable_uncurry_blockWeylOrbit : Measurable (Function.uncurry (blockWeylOrbit Ts)) :=
  (measurable_blockWeylOrbitMap Ts).comp (piPairEquiv (Q := fun i =>
    LeftQuotient (Ts i).val) (A := fun i => (Ts i).regularPoints)).symm.measurable

/-- The absolute Weyl discriminant of the torus tuple in the block Levi. -/
def blockWeylDiscriminantWeight (t : ∀ i, (Ts i).regularPoints) : ℝ≥0 :=
  ∏ i, (Ts i).discriminantWeight (t i)

theorem measurable_blockWeylDiscriminantWeight : Measurable (blockWeylDiscriminantWeight Ts) :=
  Finset.measurable_prod _ fun i _ =>
    ((Ts i).isLocallyConstant_discriminantWeight (Ts i).weylDiscriminant_ne_zero).continuous.measurable.comp
      (measurable_pi_apply i)

omit [∀ i : Fin B.length, MeasurableSpace (GeneralLinear (B.size i) F)]
  [∀ i : Fin B.length, BorelSpace (GeneralLinear (B.size i) F)] in
theorem blockWeylDiscriminantWeight_pos (t : ∀ i, (Ts i).regularPoints) :
    0 < blockWeylDiscriminantWeight Ts t :=
  Finset.prod_pos fun i _ => (Ts i).discriminantWeight_pos (t i) ((Ts i).weylDiscriminant_ne_zero (t i))

/-- The orbit integral on the block quotients weighted by the block discriminant
and divided by the Levi Weyl order. -/
def blockWeylLeviOrbitIntegrand (T : CompactJacquetSlopeTorus F B)
    (ν : ∀ i, Measure (LeftQuotient (Ts i).val)) (f : B.Levi F → ℂ)
    (t : ∀ i, (Ts i).regularPoints) : ℂ :=
  ((Nat.card (T.val.LeviRationalWeylGroup B) : ℝ≥0∞)⁻¹).toReal •
    ((blockWeylDiscriminantWeight Ts t : ℝ) • ∫ q, f (blockWeylOrbit Ts q t) ∂Measure.pi ν)

end Levi

section Pushforward

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {B : BlockShape n}
  [∀ i : Fin B.length, MeasurableSpace (GeneralLinear (B.size i) F)]
  [∀ i : Fin B.length, BorelSpace (GeneralLinear (B.size i) F)]

set_option maxHeartbeats 800000 in
/-- With separate quotient and torus coordinates, the product Weyl measure pushes
forward to the Levi region measure multiplied by the Levi Weyl order. -/
theorem map_blockWeylOrbit_restrict_chamber
    (T : CompactJacquetSlopeTorus F B) (a : B.Levi F)
    (ha : IsRegularSemisimple (B.leviEmbedding F a))
    (hT : glCentralizer (B.leviEmbedding F a) = T.val.val)
    (μ : ∀ i, Measure (GeneralLinear (B.size i) F))
    [∀ i, SigmaFinite (μ i)] :
    let Ts := blockCentralizerTorus B a ha
    ∀ (ν : ∀ i, Measure (LeftQuotient (Ts i).val)) (τ : ∀ i, Measure (Ts i).regularPoints)
      [∀ i, SigmaFinite (ν i)] [∀ i, SigmaFinite (τ i)],
      (∀ i, (Ts i).HasOrdinaryLocalPushforwards (μ i)
        ((Ts i).weightedOrdinaryOrbitMeasure (ν i) (τ i) (Ts i).discriminantWeight)) →
      (((Measure.pi ν).prod ((Measure.pi τ).restrict (blockWeylTorusChamber Ts))).withDensity
          (fun z => (blockWeylDiscriminantWeight Ts z.2 : ℝ≥0∞))).map
          (Function.uncurry (blockWeylOrbit Ts)) =
        (Nat.card (T.val.LeviRationalWeylGroup B) : ℝ≥0∞) •
          (Measure.pi μ).restrict T.leviOrbitRange := by
  intro Ts ν τ _ _ hlocal
  let _ (i : Fin B.length) : SecondCountableTopology (GeneralLinear (B.size i) F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F (B.size i)
  let e := piPairEquiv (Q := fun i => LeftQuotient (Ts i).val) (A := fun i => (Ts i).regularPoints)
  let ρ (i) := (Ts i).weightedOrdinaryOrbitMeasure (ν i) (τ i) (Ts i).discriminantWeight
  let τ' (i) := (τ i).withDensity fun t => ((Ts i).discriminantWeight t : ℝ≥0∞)
  have hw (i) : Measurable (Ts i).discriminantWeight :=
    ((Ts i).isLocallyConstant_discriminantWeight (Ts i).weylDiscriminant_ne_zero).continuous.measurable
  have hρ (i) : ρ i = (ν i).prod (τ' i) := (prod_withDensity_right
    (hw i).coe_nnreal_ennreal).symm
  have hmap : (Measure.pi ρ).map e =
      ((Measure.pi ν).prod (Measure.pi τ)).withDensity
        (fun z => (blockWeylDiscriminantWeight Ts z.2 : ℝ≥0∞)) := by
    calc
      _ = (Measure.pi ν).prod (Measure.pi τ') := by
        rw [show ρ = fun i => (ν i).prod (τ' i) from funext hρ]
        exact (measurePreserving_piPairEquiv ν τ').map_eq
      _ = _ := by
        rw [pi_withDensity_fin τ (fun i => (Ts i).discriminantWeight) hw]
        exact prod_withDensity_right
          (measurable_blockWeylDiscriminantWeight Ts).coe_nnreal_ennreal
  let C := blockWeylTorusChamber Ts
  have hC : MeasurableSet C := measurableSet_blockWeylTorusChamber Ts
  have hpre : e ⁻¹' (univ ×ˢ C) = blockWeylOrbitMap Ts ⁻¹' T.leviOrbitRange := by
    ext x
    simpa [C, blockWeylTorusChamber, e, piPairEquiv] using
      (T.blockWeylOrbitMap_mem_leviOrbitRange_iff a ha hT x).symm
  have hr : (((Measure.pi ν).prod ((Measure.pi τ).restrict C)).withDensity
        (fun z => (blockWeylDiscriminantWeight Ts z.2 : ℝ≥0∞))) =
      ((Measure.pi ρ).restrict (blockWeylOrbitMap Ts ⁻¹' T.leviOrbitRange)).map e := by
    rw [← hpre, ← e.restrict_map, hmap, restrict_withDensity (MeasurableSet.univ.prod hC),
      ← Measure.prod_restrict, Measure.restrict_univ]
  have hblock := blockWeylOrbitMeasure F n B Ts μ ρ hlocal T.leviOrbitRange
    T.isOpen_leviOrbitRange.measurableSet
  have hrange : T.leviOrbitRange ∩ range (blockWeylOrbitMap Ts) = T.leviOrbitRange := by
    rw [← T.regularLeviChamber_inter_range_blockWeylOrbitMap a ha hT, inter_assoc, inter_self]
  rw [hr, Measure.map_map (measurable_uncurry_blockWeylOrbit Ts) e.measurable]
  change ((Measure.pi ρ).restrict (blockWeylOrbitMap Ts ⁻¹' T.leviOrbitRange)).map
    (blockWeylOrbitMap Ts) = _
  rw [hblock, hrange, T.val.natCard_leviRationalWeylGroup_eq_prod B a ha hT, Nat.cast_prod]

end Pushforward

/-- The integral on a regular Levi slope region is the normalized, discriminant-weighted
iterated integral over the product of the block Weyl coordinates. -/
def CompactJacquetLeviWeylIntegralStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (B : BlockShape n)
    [∀ i : Fin B.length, MeasurableSpace (GeneralLinear (B.size i) F)]
    [∀ i : Fin B.length, BorelSpace (GeneralLinear (B.size i) F)]
    (T : CompactJacquetSlopeTorus F B) (a : B.Levi F)
    (ha : IsRegularSemisimple (B.leviEmbedding F a)),
    glCentralizer (B.leviEmbedding F a) = T.val.val →
    let Ts := blockCentralizerTorus B a ha
    ∀ (μ : ∀ i, Measure (GeneralLinear (B.size i) F))
      (ν : ∀ i, Measure (LeftQuotient (Ts i).val)) (τ : ∀ i, Measure (Ts i).regularPoints)
      [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] [∀ i, SigmaFinite (τ i)],
      (∀ i, (Ts i).HasOrdinaryLocalPushforwards (μ i)
        ((Ts i).weightedOrdinaryOrbitMeasure (ν i) (τ i) (Ts i).discriminantWeight)) →
      ∀ f : B.Levi F → ℂ, IntegrableOn f T.leviOrbitRange (Measure.pi μ) →
        let C := blockWeylTorusChamber Ts
        let J := blockWeylLeviOrbitIntegrand Ts T ν f
        (∀ᵐ t ∂(Measure.pi τ).restrict C,
          Integrable (fun q => f (blockWeylOrbit Ts q t)) (Measure.pi ν)) ∧
        IntegrableOn J C (Measure.pi τ) ∧
        (∫ t in C, ‖J t‖ ∂Measure.pi τ) ≤ ∫ m in T.leviOrbitRange, ‖f m‖ ∂Measure.pi μ ∧
        (∫ m in T.leviOrbitRange, f m ∂Measure.pi μ) = ∫ t in C, J t ∂Measure.pi τ

theorem compactJacquetLeviWeylIntegral : CompactJacquetLeviWeylIntegralStatement.{u} := by
  intro F _ _ _ _ n B _ _ T a ha hT Ts μ ν τ _ _ _ hlocal f hf C J
  let c := (Nat.card (T.val.LeviRationalWeylGroup B) : ℝ≥0∞)
  let p := Function.uncurry (blockWeylOrbit Ts)
  let w := blockWeylDiscriminantWeight Ts
  let ρ := ((Measure.pi ν).prod ((Measure.pi τ).restrict C)).withDensity
    (fun z => (w z.2 : ℝ≥0∞))
  have hp : Measurable p := measurable_uncurry_blockWeylOrbit Ts
  have hmap : ρ.map p = c • (Measure.pi μ).restrict T.leviOrbitRange :=
    map_blockWeylOrbit_restrict_chamber T a ha hT μ ν τ hlocal
  have hfMap : Integrable f (ρ.map p) := by
    rw [hmap]
    exact hf.smul_measure (by simp [c])
  have hFubini := Analysis.integral_prod_withDensity_snd
    (measurable_blockWeylDiscriminantWeight Ts)
    (ae_of_all ((Measure.pi τ).restrict C) (blockWeylDiscriminantWeight_pos Ts))
    (hfMap.comp_measurable hp)
  let H (t : ∀ i, (Ts i).regularPoints) :=
    (w t : ℝ) • ∫ q, f (blockWeylOrbit Ts q t) ∂Measure.pi ν
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact_mod_cast (T.val.natCard_leviRationalWeylGroup_pos B).ne'
  have hcancel : c⁻¹.toReal * c.toReal = 1 := by
    rw [← ENNReal.toReal_mul, ENNReal.inv_mul_cancel hc (by simp [c]), ENNReal.toReal_one]
  refine ⟨hFubini.1, hFubini.2.1.smul c⁻¹.toReal, ?_, ?_⟩
  · have hnorm (t : ∀ i, (Ts i).regularPoints) : ‖J t‖ = c⁻¹.toReal • ‖H t‖ := by
      change ‖c⁻¹.toReal • H t‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, smul_eq_mul]
    calc
      _ = c⁻¹.toReal • (∫ t in C, ‖H t‖ ∂Measure.pi τ) := by simp_rw [hnorm, integral_smul]
      _ ≤ c⁻¹.toReal • ∫ z, ‖f (p z)‖ ∂ρ :=
        mul_le_mul_of_nonneg_left hFubini.2.2.2 ENNReal.toReal_nonneg
      _ = _ := by
        rw [← integral_map hp.aemeasurable hfMap.norm.aestronglyMeasurable,
          hmap, integral_smul_measure, smul_smul, hcancel, one_smul]
  · symm
    change (∫ t in C, c⁻¹.toReal • H t ∂Measure.pi τ) = _
    rw [integral_smul]
    have hprod : (∫ z, f (p z) ∂ρ) = ∫ t in C, H t ∂Measure.pi τ := hFubini.2.2.1
    rw [← hprod, ← integral_map hp.aemeasurable hfMap.aestronglyMeasurable,
      hmap, integral_smul_measure, smul_smul, hcancel, one_smul]

end Langlands.BaseChange
