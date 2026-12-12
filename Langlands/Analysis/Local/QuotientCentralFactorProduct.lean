import Langlands.Analysis.Local.QuotientNormalizingFunction

/-! # Passing a product integration formula with a central factor to left quotients -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory Set _root_.Topology
open scoped ENNReal

universe u v w w'

variable {G : Type u} {M : Type v} {Y : Type w} {X : Type w'} [Group G] [Group M]
  (H : Subgroup G) (J : Subgroup M) (j : M →* G) (hjJ : ∀ s : J, j (s : M) ∈ H) (k : X → G)

private theorem leftQuotientMap_mul_of_mem (h : H) (g : G) :
    leftQuotientMap H (h.val * g) = leftQuotientMap H g := by
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  simp [mul_inv_rev]

/-- The map `(J m, x) ↦ H j(m) k(x)` from `J \ M × X` to `H \ G`, for a homomorphism `j` that
carries `J` into `H`. -/
def quotientSubgroupProductMap (p : LeftQuotient J × X) : LeftQuotient H :=
  descend J (fun m => leftQuotientMap H (j m * k p.2)) (fun s m => by
    rw [map_mul, mul_assoc]
    exact leftQuotientMap_mul_of_mem H ⟨j s, hjJ s⟩ _) p.1

@[simp]
theorem quotientSubgroupProductMap_mk (m : M) (x : X) :
    quotientSubgroupProductMap H J j hjJ k (leftQuotientMap J m, x) =
      leftQuotientMap H (j m * k x) := rfl

variable [TopologicalSpace G] [TopologicalSpace M] [TopologicalSpace X]
  [IsTopologicalGroup G] [IsTopologicalGroup M]

theorem continuous_quotientSubgroupProductMap (hj : Continuous j) (hk : Continuous k) :
    Continuous (quotientSubgroupProductMap H J j hjJ k) := by
  apply ((leftQuotient_isOpenQuotientMap J).prodMap
    (IsOpenQuotientMap.id (X := X))).isQuotientMap.continuous_iff.mpr
  change Continuous fun p : M × X => leftQuotientMap H (j p.1 * k p.2)
  exact (leftQuotient_isOpenQuotientMap H).continuous.comp
    ((hj.comp continuous_fst).mul (hk.comp continuous_snd))

variable [TopologicalSpace Y]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
  {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
  {μM : Measure M} [IsFiniteMeasureOnCompacts μM]
  {μH : Measure H} [IsFiniteMeasureOnCompacts μH] [μH.IsMulRightInvariant]
  {μJ : Measure J} [IsFiniteMeasureOnCompacts μJ] [μJ.IsMulRightInvariant]
  {νG : Measure (LeftQuotient H)} {νM : Measure (LeftQuotient J)}

/-- **Descent of a product integration formula with a central factor.** Let `j : M → G` carry
`J` into `H`, and let `a : Y → H` take values commuting with `j(M)`, such that
`(s, y) ↦ j(s) a(y)` carries `μJ ⊗ ρY` to `c' • μH`. If `(m, y, x) ↦ j(m) a(y) k(x)` carries
`μM ⊗ ρY ⊗ ρ` to `c • μG`, then `(J m, x) ↦ H j(m) k(x)` carries `c' • (νM ⊗ ρ)` to `c • νG`
for compatible quotient measures `νM` and `νG`. -/
theorem IsCompatible.map_quotientSubgroupProduct
    (hH : IsClosed (H : Set G)) (hJ : IsClosed (J : Set M))
    (hj : Continuous j) (hk : Continuous k)
    (a : Y → G) (ha : Continuous a) (haH : ∀ y, a y ∈ H) (hcomm : ∀ m y, Commute (j m) (a y))
    (hG : IsCompatible H μG μH νG) (hM : IsCompatible J μM μJ νM)
    (ρY : Measure Y) [SFinite ρY] (ρ : Measure X) [SFinite ρ] (c c' : ℝ≥0∞)
    (hJY : (μJ.prod ρY).map
      (fun p : J × Y => (⟨j p.1 * a p.2, H.mul_mem (hjJ p.1) (haH p.2)⟩ : H)) = c' • μH)
    (hmap : (μM.prod (ρY.prod ρ)).map
      (fun p : M × (Y × X) => j p.1 * a p.2.1 * k p.2.2) = c • μG)
    (r : G → ℝ≥0∞) (hr : IsNormalizingFunction H μH r) :
    c' • (νM.prod ρ).map (quotientSubgroupProductMap H J j hjJ k) = c • νG := by
  have : LocallyCompactSpace (LeftQuotient J) := leftQuotient_locallyCompactSpace J
  have : SecondCountableTopology (LeftQuotient J) :=
    (leftQuotient_isOpenQuotientMap J).secondCountableTopology
  have : νM.Regular := hM.regular
  have : LocallyCompactSpace J := hJ.locallyCompactSpace
  have : SecondCountableTopology J :=
    TopologicalSpace.Subtype.secondCountableTopology (J : Set M)
  let φ : M × (Y × X) → G := fun p => j p.1 * a p.2.1 * k p.2.2
  have hφ : Measurable φ :=
    (((hj.comp continuous_fst).mul (ha.comp (continuous_fst.comp continuous_snd))).mul
      (hk.comp (continuous_snd.comp continuous_snd))).measurable
  let Ψ := quotientSubgroupProductMap H J j hjJ k
  have hΨ : Measurable Ψ :=
    (continuous_quotientSubgroupProductMap H J j hjJ k hj hk).measurable
  have hq : Measurable (leftQuotientMap H) :=
    (leftQuotient_isOpenQuotientMap H).continuous.measurable
  let e : J × Y → H := fun p => ⟨j p.1 * a p.2, H.mul_mem (hjJ p.1) (haH p.2)⟩
  have he : Measurable e :=
    (((hj.comp (continuous_subtype_val.comp continuous_fst)).mul
      (ha.comp continuous_snd)).subtype_mk _).measurable
  have hφe (s : J) (m : M) (y : Y) (x : X) :
      φ (s.val * m, (y, x)) = (e (s, y)).val * (j m * k x) := by
    simp only [φ, e, map_mul]
    rw [mul_assoc (j s) (j m) (a y), (hcomm m y).eq]
    simp only [mul_assoc]
  have hIntegral (f : LeftQuotient H → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ q, f q ∂(c' • (νM.prod ρ).map Ψ)) = ∫⁻ q, f q ∂(c • νG) := by
    let F : G → ℝ≥0∞ := fun g => f (leftQuotientMap H g) * r g
    have hF : Measurable F := (hf.comp hq).mul hr.measurable
    have hFφ : Measurable fun p : (M × X) × Y => F (φ (p.1.1, (p.2, p.1.2))) :=
      hF.comp (hφ.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
    have hFφ' : Measurable fun p : M × X => ∫⁻ y, F (φ (p.1, (y, p.2))) ∂ρY :=
      hFφ.lintegral_prod_right'
    have hFiber (x : X) :
        (∫⁻ m, ∫⁻ y, F (φ (m, (y, x))) ∂ρY ∂μM) = c' * ∫⁻ q, f (Ψ (q, x)) ∂νM := by
      have hx : Measurable fun m : M => ∫⁻ y, F (φ (m, (y, x))) ∂ρY :=
        hFφ'.comp (measurable_id.prodMk measurable_const)
      rw [hM.lintegral_eq_lintegral_quotientAverageENNReal hJ _ hx,
        ← lintegral_const_mul _ (show Measurable fun q => f (Ψ (q, x)) from
          (hf.comp hΨ).comp (measurable_id.prodMk measurable_const))]
      apply lintegral_congr
      intro q
      induction q using Quotient.inductionOn with
      | h m =>
        rw [quotientAverageENNReal_mk]
        let b : G := j m * k x
        have hb : Measurable fun h : H => r (h.val * b) :=
          hr.measurable.comp (continuous_subtype_val.mul_const b).measurable
        have hbe : Measurable fun p : J × Y => f (leftQuotientMap H b) * r ((e p).val * b) :=
          measurable_const.mul (hb.comp he)
        calc (∫⁻ s : J, ∫⁻ y, F (φ (s.val * m, (y, x))) ∂ρY ∂μJ)
            = ∫⁻ s : J, ∫⁻ y, f (leftQuotientMap H b) * r ((e (s, y)).val * b) ∂ρY ∂μJ := by
              refine lintegral_congr fun s => lintegral_congr fun y => ?_
              simp only [F, hφe s m y x]
              rw [leftQuotientMap_mul_of_mem H (e (s, y)) b]
          _ = ∫⁻ p : J × Y, f (leftQuotientMap H b) * r ((e p).val * b) ∂(μJ.prod ρY) :=
              (lintegral_prod _ hbe.aemeasurable).symm
          _ = f (leftQuotientMap H b) * ∫⁻ h : H, r (h.val * b) ∂((μJ.prod ρY).map e) := by
              rw [lintegral_const_mul _ (show Measurable fun p : J × Y => r ((e p).val * b) from
                hb.comp he), lintegral_map hb he]
          _ = c' * f (Ψ (leftQuotientMap J m, x)) := by
              change (μJ.prod ρY).map e = c' • μH at hJY
              rw [hJY, lintegral_smul_measure, hr.lintegral_eq_one, smul_eq_mul, mul_one,
                mul_comm]
              rfl
    have hDesc : (∫⁻ g, F g ∂μG) = ∫⁻ q, f q ∂νG := by
      rw [hG.lintegral_eq_lintegral_quotientAverageENNReal hH F hF]
      apply lintegral_congr
      intro q
      induction q using Quotient.inductionOn with
      | h g =>
        rw [quotientAverageENNReal_mk]
        change (∫⁻ s : H, f (leftQuotientMap H (s.val * g)) * r (s.val * g) ∂μH) = _
        simp_rw [leftQuotientMap_mul_of_mem]
        have hg : Measurable fun s : H => r (s.val * g) :=
          hr.measurable.comp (continuous_subtype_val.mul_const g).measurable
        rw [lintegral_const_mul _ hg, hr.lintegral_eq_one, mul_one]
        rfl
    have hFφm : Measurable fun p : M × (Y × X) => F (φ p) := hF.comp hφ
    calc
      (∫⁻ q, f q ∂(c' • (νM.prod ρ).map Ψ)) = c' * ∫⁻ p, f (Ψ p) ∂νM.prod ρ := by
        rw [lintegral_smul_measure, lintegral_map hf hΨ, smul_eq_mul]
      _ = c' * ∫⁻ x, ∫⁻ q, f (Ψ (q, x)) ∂νM ∂ρ := by
        rw [lintegral_prod_symm (fun p => f (Ψ p)) (hf.comp hΨ).aemeasurable]
      _ = ∫⁻ x, c' * ∫⁻ q, f (Ψ (q, x)) ∂νM ∂ρ :=
        (lintegral_const_mul _ (hf.comp hΨ).lintegral_prod_left').symm
      _ = ∫⁻ x, ∫⁻ m, ∫⁻ y, F (φ (m, (y, x))) ∂ρY ∂μM ∂ρ :=
        lintegral_congr fun x => (hFiber x).symm
      _ = ∫⁻ m, ∫⁻ x, ∫⁻ y, F (φ (m, (y, x))) ∂ρY ∂ρ ∂μM :=
        (lintegral_lintegral_swap hFφ'.aemeasurable).symm
      _ = ∫⁻ m, ∫⁻ yx, F (φ (m, yx)) ∂(ρY.prod ρ) ∂μM := by
        refine lintegral_congr fun m => ?_
        rw [lintegral_prod_symm (fun yx => F (φ (m, yx)))
          (hFφm.comp (measurable_const.prodMk measurable_id)).aemeasurable]
      _ = ∫⁻ p, F (φ p) ∂μM.prod (ρY.prod ρ) :=
        (lintegral_prod _ hFφm.aemeasurable).symm
      _ = ∫⁻ g, F g ∂(μM.prod (ρY.prod ρ)).map φ := (lintegral_map hF hφ).symm
      _ = ∫⁻ q, f q ∂(c • νG) := by
        change (μM.prod (ρY.prod ρ)).map φ = c • μG at hmap
        rw [hmap, lintegral_smul_measure, lintegral_smul_measure, hDesc]
  ext s hs
  simpa only [lintegral_indicator_one hs] using hIntegral (s.indicator 1)
    (measurable_one.indicator hs)

end Langlands.QuotientIntegration
