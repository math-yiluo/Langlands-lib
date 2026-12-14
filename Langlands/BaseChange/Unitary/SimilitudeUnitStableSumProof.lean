import Langlands.BaseChange.Unitary.SimilitudeUnitStableSum
import Langlands.BaseChange.Unitary.SimilitudeRationalOrbitClosedProof
import Langlands.Global.AdelicLocalDensity
import Langlands.Analysis.Local.QuotientMass

/-! Positivity on the class through the given rational point. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private theorem positive_fibre {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X] [T2Space X] [SigmaCompactSpace X]
    {mu : Measure X} (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id X) mu)
    (f : X → ℂ) (hf : Continuous f) (hk : HasCompactSupport f) (hu : ∀ x, f x = 0 ∨ f x = 1)
    (g : X) (hg : f g = 1) (hc : IsClosed (Set.range fun x : X => x⁻¹ * g * x))
    {p : X → Prop} (hp : p g) (a : SimilitudeFibreRepresentatives (MonoidHom.id X) p) :
    ∃ c : ℝ≥0, 0 < c ∧ (∑ s, m.value f (a.point s)) = (c : ℂ) := by
  let C := fun x => twistedCentralizer (MonoidHom.id X) x
  let F := fun x => twistedOrbitFunction (MonoidHom.id X) x f
  let I := fun x => ∫ q, (F x q).re ∂m.quotient x
  have hF (x : X) (q : LeftQuotient (C x)) : F x q = 0 ∨ F x q = 1 := by
    induction q using Quotient.inductionOn with
    | h y => exact hu _
  have hnn (x : X) (q : LeftQuotient (C x)) : 0 ≤ (F x q).re := by
    rcases hF x q with h|h <;> simp [h]
  have he (x : X) : m.value f x = (I x : ℂ) := by
    unfold I
    rw [← integral_complex_ofReal]
    change (∫ q, F x q ∂m.quotient x) = _
    apply integral_congr_ae
    exact Eventually.of_forall fun q => by rcases hF x q with h|h <;> simp [h]
  obtain ⟨s, y, -, hy⟩ := a.covers g hp
  change y⁻¹ * a.point s * y = g at hy
  have hc' : IsClosed (TwistedOrbit (ContinuousMulEquiv.refl X) (a.point s)) := by
    convert hc using 1
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨y⁻¹ * x, ?_⟩
      change _ = x⁻¹ * a.point s * x
      rw [← hy]
      group
    · rintro ⟨x, rfl⟩
      refine ⟨y * x, ?_⟩
      change (y * x)⁻¹ * a.point s * (y * x) = _
      rw [← hy]
      group
  have := m.centralizerRightInvariant (a.point s)
  have hq := m.compatible (a.point s)
  have hreg : (m.quotient (a.point s)).Regular := hq.regular
  have hfin : IsFiniteMeasureOnCompacts (m.quotient (a.point s)) := by infer_instance
  have := hq.isOpenPosMeasure
  have hint : Integrable (F (a.point s)) (m.quotient (a.point s)) :=
    @twistedOrbitFunction_integrable_of_isClosed X _ _ (ContinuousMulEquiv.refl X) (a.point s)
      _ _ _ _ hc' (leftQuotientMeasurableSpace (C (a.point s)))
      (leftQuotient_borelSpace (C (a.point s))) (m.quotient (a.point s)) hfin f hf hk
  have hcont : Continuous (F (a.point s)) := by
    rw [(leftQuotient_isOpenQuotientMap (C (a.point s))).isQuotientMap.continuous_iff]
    exact hf.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  have hpos : 0 < I (a.point s) := by
    refine integral_pos_of_integrable_nonneg_nonzero (Complex.continuous_re.comp hcont)
      hint.re (hnn _) (x := Quotient.mk _ y) ?_
    change (f (y⁻¹ * a.point s * y)).re ≠ 0
    simp [hy, hg]
  have hsum : 0 < ∑ t, I (a.point t) := Finset.sum_pos'
    (fun t _ => integral_nonneg (hnn _)) ⟨s, Finset.mem_univ _, hpos⟩
  refine ⟨⟨_, hsum.le⟩, hsum, ?_⟩
  change _ = ((∑ t, I (a.point t) : ℝ) : ℂ)
  simp_rw [he, Complex.ofReal_sum]

/-- The tensor level is open, and the local class containing the given
point contributes a strictly positive term on the resulting cofinite set. -/
theorem similitudeUnitStableSum : SimilitudeUnitStableSum := by
  intro k _ _ G _ _ S U
  have hall (y : AdelicGroupPoints k G) :
      ∀ᶠ v in cofinite, atPlace k G (.inr v) y ∈ U.level v := by
    have ht : Tendsto (fun s => finite k G ((truncate k G s y)⁻¹ * y)) atTop (𝓝 1) := by
      have h : Continuous (finite k G) := (finite k G).continuous
      have he := (h.tendsto (y⁻¹ * y)).comp
        ((tendsto_truncate k G y).inv.mul (tendsto_const_nhds (x := y)))
      rw [inv_mul_cancel, map_one] at he
      exact he
    obtain ⟨s, hs⟩ := (ht.eventually (U.openProduct.eventually_mem
      (show ∀ v, finiteTensorProjection k G v 1 ∈ U.level v by
        intro v; rw [map_one]; exact (U.level v).one_mem))).exists
    have ho : ∀ᶠ w in cofinite, w ∉ s := s.finite_toSet.compl_mem_cofinite
    filter_upwards [Sum.inr_injective.tendsto_cofinite.eventually ho] with v hv
    have h := hs v
    rw [finiteTensorProjection_finite, map_mul, map_inv, atPlace_truncate, ite_eq_right hv,
      inv_one, one_mul] at h
    exact h
  refine ⟨hall, ?_⟩
  intro i d f g
  have horb := (similitudeRationalOrbitClosed k G i d (1 : Aut G)
    (fun a => adelicAut_one_apply k _) g).2
  have hS : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  filter_upwards [hS, hall (rational k G g)] with v hv hgv
  intro m a
  refine positive_fibre m (f.atFinite v) (f.atFinite v).continuous (f.atFinite v).hasCompactSupport
    ?_ (atPlace k G (.inr v) (rational k G g)) ?_ ?_ ?_ a
  · intro x
    rw [f.unitAway v hv]
    by_cases h : x ∈ U.level v
    · exact Or.inr (Set.indicator_of_mem h _)
    · exact Or.inl (Set.indicator_of_notMem h _)
  · rw [f.unitAway v hv, Set.indicator_of_mem hgv]
    rfl
  · convert horb (.inr v) using 2
    funext x
    rw [twistedConj_apply, affinePointsTarget_apply]
    change _ = _ * (x ≫ 𝟙 _)
    rw [Category.comp_id]
  · exact ⟨1, Subgroup.mem_top _, by simp⟩

end Langlands.BaseChange.Unitary
