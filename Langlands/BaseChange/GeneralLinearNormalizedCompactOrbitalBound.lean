import Langlands.BaseChange.GeneralLinearInverseDiscriminantLocalIntegrability
import Langlands.BaseChange.OrdinaryWeylHaarLocalPushforwards

/-! # Discriminant-normalized compact orbital masses on `GL_n` -/

noncomputable section

namespace Langlands.BaseChange

open HarmonicAnalysis HarmonicAnalysis.UnitConjugation JacquetLanglands MeasureTheory
  QuotientIntegration Set
open scoped ENNReal NNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

private abbrev Mat (F : Type u) (n : ℕ) := Matrix (Fin n) (Fin n) F

private theorem glCentralizer_eq_conjugationCentralizer {F : Type u} [Field F] {n : ℕ}
    (x : GeneralLinear n F) : glCentralizer x = conjugationCentralizer x.val := by
  ext g
  rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff,
    mem_conjugationCentralizer_iff]
  exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩

private theorem val_mem_regularSet {F : Type u} [Field F] {n : ℕ}
    {g : GeneralLinear n F} (hg : IsRegularSemisimple g) : g.val ∈ regularSet F (Mat F n) := by
  change adjointEta F g.val ≠ 0
  rw [adjointEta_generalLinear_eq g hg]
  have hD := (det_ordinaryWeylDifferential g hg).1.ne_zero
  rw [(det_ordinaryWeylDifferential g hg).2] at hD
  exact mul_ne_zero hD (pow_ne_zero _ g.det_ne_zero)

private theorem isClosedEmbedding_orbitValues {F : Type u} [Field F] [CharZero F]
    [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F] {n : ℕ}
    [IsModuleTopology F (Mat F n)]
    {t : GeneralLinear n F} (ht : IsRegularSemisimple t)
    (H : Subgroup (GeneralLinear n F)) (hH : H = conjugationCentralizer t.val)
    (p : LeftQuotient H → GeneralLinear n F)
    (hp : ∀ g, p (leftQuotientMap H g) = g⁻¹ * t * g) :
    _root_.Topology.IsClosedEmbedding (fun q => (p q).val) := by
  subst H
  have h : (fun q => (p q).val) = orbitalPoint t.val := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => exact congrArg Units.val (hp g)
  rw [h]
  exact isClosedEmbedding_orbitalPoint_of_regular (F := F) t.val (val_mem_regularSet ht)

/-- For a compact open test set, the normalized orbital masses are uniformly
bounded on the regular points of each maximal torus. -/
def GeneralLinearNormalizedCompactOrbitalBoundStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (μG : Measure (GeneralLinear n F)) [μG.IsHaarMeasure]
    (T : WeylTorus F n) (μT : Measure T.val) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient T.val)), IsCompatible T.val μG μT ν →
    ∀ S : Set (GeneralLinear n F), IsCompact S → IsOpen S →
      ∃ b : ℝ, 0 ≤ b ∧ ∀ t : T.regularPoints,
        ENNReal.ofReal (Real.sqrt (T.discriminantWeight t : ℝ)) *
          ν {q | T.ordinaryOrbitMap (q, t) ∈ S} ≤ ENNReal.ofReal b

set_option maxHeartbeats 600000 in
/-- Transfer the Lie algebra bound through the open embedding of the units. -/
theorem generalLinearNormalizedCompactOrbitalBound :
    GeneralLinearNormalizedCompactOrbitalBoundStatement.{u} := by
  intro F _ _ _ _ _ n _ _ μG _ T μT _ _ ν hν S hSc hSo
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  have : IsModuleTopology F (Mat F n) :=
    inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  have : IsTopologicalRing (Mat F n) := IsModuleTopology.isTopologicalRing F _
  have : T2Space (Mat F n) := t2Space_of_finiteDimensional F _
  let : MeasurableSpace (Mat F n) := borel (Mat F n)
  let : BorelSpace (Mat F n) := ⟨rfl⟩
  let G := GeneralLinear n F
  have hval := finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := Mat F n)
  let U := (Units.val : G → Mat F n) '' S
  have hUc : IsCompact U := hSc.image hval.continuous
  have hUo : IsOpen U := hval.isOpenMap S hSo
  let f : SchwartzBruhat (Mat F n) :=
    Hecke.TestFunction.characteristic ⟨hUc.isClosed, hUo⟩ hUc
  let a := LocalField.residueNormalizedAbsoluteValue F
  let d (g : G) := Real.sqrt (a (g.val.det ^ (n - 1)))
  have hd : Continuous d :=
    Real.continuous_sqrt.comp ((Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
      (Units.continuous_val.matrix_det.pow _))
  have hdpos (g : G) : 0 < d g :=
    Real.sqrt_pos_of_pos (a.pos (pow_ne_zero _ g.det_ne_zero))
  have hdInv : Continuous (fun g => (d g)⁻¹) := hd.inv₀ fun g => (hdpos g).ne'
  obtain ⟨B, hB⟩ := hSc.exists_bound_of_continuousOn hdInv.continuousOn
  obtain ⟨x, hx, hxT⟩ := T.property
  have hxLie := val_mem_regularSet hx
  have hTx : T.val = conjugationCentralizer x.val :=
    hxT.symm.trans (glCentralizer_eq_conjugationCentralizer x)
  have bound (H : Subgroup G) (hH : H = conjugationCentralizer x.val)
      (hHT : H = T.val) (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
      (νH : Measure (LeftQuotient H)) (hνH : IsCompatible H μG μH νH)
      (p : LeftQuotient H → T.regularPoints → G)
      (hp : ∀ g t, p (leftQuotientMap H g) t = g⁻¹ * t.val.val * g) :
      ∃ b : ℝ, 0 ≤ b ∧ ∀ t : T.regularPoints,
        ENNReal.ofReal (Real.sqrt (T.discriminantWeight t : ℝ)) *
          νH {q | p q t ∈ S} ≤ ENNReal.ofReal b := by
    subst H
    let C := Subalgebra.centralizer F ({x.val} : Set (Mat F n))
    have hC : ∀ y z : C, y * z = z * y :=
      (regularCentralizerStructure F (Mat F n) x.val hxLie).2.2.1
    have : νH.Regular := hνH.regular
    obtain ⟨b, hb, hOrb⟩ :=
      normalizedCartanOrbitalBound F (Mat F n) x.val hxLie hC μG μH νH hνH f
    refine ⟨max B 0 * b, mul_nonneg (le_max_right _ _) hb, fun t => ?_⟩
    let E := {q | p q t ∈ S}
    change ENNReal.ofReal (Real.sqrt (T.discriminantWeight t : ℝ)) * νH E ≤ _
    by_cases hE : E.Nonempty
    · obtain ⟨q₀, hq₀⟩ := hE
      have hTt := (T.glCentralizer_eq_of_regularPoint t).symm.trans
        (glCentralizer_eq_conjugationCentralizer t.val.val)
      have hEmbed := isClosedEmbedding_orbitValues t.property _ (hHT.trans hTt)
        (fun q => p q t) (fun g => hp g t)
      have hEpre : E = (fun q => (p q t).val) ⁻¹' U := by
        ext q
        change p q t ∈ S ↔ (p q t).val ∈ U
        refine ⟨fun h => mem_image_of_mem _ h, fun ⟨s, hs, h⟩ => ?_⟩
        rwa [← Units.val_injective h]
      have hEc : IsCompact E := hEpre ▸ hEmbed.isCompact_preimage hUc
      have hEm : MeasurableSet E := hEpre ▸ hEmbed.continuous.measurable hUo.measurableSet
      have hEf : νH E ≠ ∞ := hEc.measure_lt_top.ne
      let y : C := ⟨t.val.val.val, (unit_mem_associativeCentralizer_iff x.val t.val.val).mpr
        (hHT.symm ▸ t.val.property)⟩
      have hy : (y : Mat F n) ∈ regularSet F (Mat F n) := val_mem_regularSet t.property
      have hpoint (q : LeftQuotient (conjugationCentralizer x.val)) :
          cartanOrbitalPoint F x.val hC (q, y) = (p q t).val := by
        induction q using Quotient.inductionOn with
        | h g => exact (congrArg Units.val (hp g t)).symm
      have hf : (fun q => f (cartanOrbitalPoint F x.val hC (q, y))) =
          E.indicator (fun _ => (1 : ℂ)) := by
        funext q
        rw [hpoint, hEpre]
        exact (indicator_comp_right (fun q => (p q t).val)).symm
      have hReal := hOrb y hy
      rw [hf, integral_indicator_const _ hEm, norm_smul, norm_one, mul_one,
        Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
        (haarAbsoluteValueComparison F).1] at hReal
      have hdT : d t.val.val = d (p q₀ t) := by
        induction q₀ using Quotient.inductionOn with
        | h g =>
          rw [show p ⟦g⟧ t = g⁻¹ * t.val.val * g from hp g t]
          let det : G →* Fˣ := Matrix.GeneralLinearGroup.det
          have hdet : det (g⁻¹ * t.val.val * g) = det t.val.val := by
            rw [map_mul, map_mul, map_inv, mul_comm _ (det g), ← mul_assoc,
              mul_inv_cancel, one_mul]
          exact congrArg (fun z : Fˣ => Real.sqrt (a ((z : F) ^ (n - 1)))) hdet.symm
      have hdB : (d t.val.val)⁻¹ ≤ max B 0 := by
        rw [hdT]
        exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hB _ hq₀).trans (le_max_left _ _))
      have hD : Real.sqrt (a (adjointEta F (y : Mat F n))) =
          Real.sqrt (T.discriminantWeight t : ℝ) * d t.val.val := by
        change Real.sqrt (a (adjointEta F t.val.val.val)) = _
        rw [adjointEta_generalLinear_eq t.val.val t.property, map_mul,
          Real.sqrt_mul (a.nonneg _)]
        rfl
      rw [← ENNReal.ofReal_toReal hEf, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = (d t.val.val)⁻¹ * (Real.sqrt (a (adjointEta F (y : Mat F n))) * (νH E).toReal) := by
          rw [hD, ← mul_assoc, mul_left_comm, inv_mul_cancel₀ (hdpos _).ne', mul_one]
        _ ≤ max B 0 * b := mul_le_mul hdB hReal
          (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg) (le_max_right _ _)
    · rw [Set.not_nonempty_iff_eq_empty.mp hE, measure_empty, mul_zero]
      exact zero_le
  exact bound T.val hTx rfl μT ν hν (fun q t => T.ordinaryOrbitMap (q, t))
    T.ordinaryOrbitMap_mk

end Langlands.BaseChange
