import Langlands.Stabilization.Local.TwistedArthur
import Langlands.Endoscopy.Weighted.FacetHeightMass
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.Endoscopy.SimultaneousTransfer.OrbitIntegrable

/-! # The weighted regular orbit and its parameter support -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open _root_.CategoryTheory GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open MeasureTheory QuotientIntegration HarmonicAnalysis Filter _root_.Topology
open Endoscopy.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj NNReal
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe v z w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {L : SourceLevi X M}

namespace ArthurData
variable (D : ArthurData.{v} L)

private theorem in_levi (p : L.L.regular) :
    stabilizer p ≤ (rationalPoints.map (L.L.levi ≫ L.L.incl)).range := by
  intro x hx
  have h := X.D.le (L.L.ambient p) hx
  rw [← L.L.centralizer_map_eq p] at h
  obtain ⟨m, _, he⟩ := h
  exact ⟨m, (L.L.points m).symm.trans he⟩

private theorem vertices_eq (p : L.L.regular) (q : LeftQuotient (stabilizer p)) (a : D.fixed) :
    D.vertices p q a = D.chambers.vertices D.project (stabilizer p) (in_levi p) q a.val := by
  change D.chambers.vertices D.project (stabilizer p) (in_levi p)
    (Quotient.mk _ q.out) a.val = _
  rw [Quotient.out_eq]

private theorem volume_eq (p : L.L.regular) (g : rationalPoints X.G) :
    arthurWeight D.volume (D.vertices p (Quotient.mk _ g)) =
      arthurWeight D.volume (D.vertex g) := by
  have h := weightTransport D.volume D.volume (LinearEquiv.refl ℝ D.V) 1 one_pos
    (by rw [one_smul]; exact Measure.map_id.symm) 1 one_pos
    (-(D.chambers.vertex D.project g 0)) (D.vertex g)
  rw [show D.vertices p (Quotient.mk _ g) =
      fun a => D.vertex g a - D.chambers.vertex D.project g 0 from
    funext fun a => D.vertices_eq p (Quotient.mk _ g) a]
  simpa only [LinearEquiv.refl_apply, one_smul, NNReal.coe_one, one_pow, one_mul,
    sub_eq_neg_add] using h

private theorem continuous_volume (p : L.L.regular) :
    Continuous (fun g : rationalPoints X.G =>
      (arthurWeight D.volume (D.vertices p (Quotient.mk _ g)) : ℂ)) := by
  have hv : IsLocallyConstant D.vertex := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    have h : ∀ᶠ x in 𝓝 g, ∀ a : D.fixed,
        (D.chambers.chart a.val).height x = (D.chambers.chart a.val).height g :=
      eventually_all.mpr fun a => (D.chambers.chart a.val).locallyConstant_height.eventually_eq g
    exact h.mono fun x hx => funext fun a => congrArg (fun y => D.project (-y)) (hx a)
  simp only [D.volume_eq]
  exact (hv.comp fun y => (arthurWeight D.volume y : ℂ)).continuous

private theorem converges [CharZero F] (p : L.L.regular)
    (f : SchwartzBruhat (rationalPoints X.G)) :
    Integrable (D.integrand p f) (X.D.neutral (L.L.ambient p)).ν := by
  let y := L.L.ambient p
  have proper := semisimpleOrbitProper X.G X.D.reductive X.α X.D.finiteOrder y.val
    (X.D.model y).toSemisimpleModel (X.D.le y)
  refine orbitIntegrable _ X.D.dg (X.D.neutral y) _ proper (D.integrand p f) ?_ ?_
  · unfold integrand arthurIntegrand
    apply (D.continuous_volume p).mul
    unfold weightedOrbit
    split
    · exact X.D.continuous.mul (f.continuous.comp
        (proper.continuous.comp continuous_quotient_mk'))
    · exact continuous_const
  · refine ⟨tsupport (f : rationalPoints X.G → ℂ), f.hasCompactSupport, ?_⟩
    intro q hq
    have hn : weightedOrbit (rationalTwist X.α) y.val (X.D.le y) X.D.ω f q ≠ 0 :=
      right_ne_zero_of_mul (show (arthurWeight D.volume (D.vertices p q) : ℂ) *
        weightedOrbit (rationalTwist X.α) y.val (X.D.le y) X.D.ω f q ≠ 0 from hq)
    unfold weightedOrbit at hn
    split at hn
    · induction q using Quotient.inductionOn with
      | _ g =>
        rw [descend_mk] at hn
        exact subset_tsupport _ (right_ne_zero_of_mul hn)
    · exact (hn rfl).elim

private def restriction (p : L.L.regular) :
    SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] (LeftQuotient (stabilizer p) → ℂ) :=
  let R := weightedRestriction (rationalTwist X.α) (L.L.ambient p).val
    (X.D.le (L.L.ambient p)) X.D.ω
  let w := fun q => (arthurWeight D.volume (D.vertices p q) : ℂ)
  { toFun := fun f q => w q * R f q
    map_add' := by
      intro f g
      funext q
      rw [map_add, Pi.add_apply, Pi.add_apply, mul_add]
    map_smul' := by
      intro c f
      funext q
      rw [map_smul, Pi.smul_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
        smul_eq_mul, mul_left_comm] }

private theorem outside {T : Type z} [TopologicalSpace T] {U : Type w} [TopologicalSpace U]
    (P : OrbitParameter M.α T) (Q : OrbitParameter X.α U) (r : T → U)
    (compact : ∀ K, IsCompact K → IsCompact (r ⁻¹' K))
    (factor : ∀ p : L.L.regular, Q.value (L.L.ambient p).val = r (P.value p.val.val))
    (f : SchwartzBruhat (rationalPoints X.G)) :
    ∃ K : Set T, IsCompact K ∧ ∀ p : L.L.regular, P.value p.val.val ∉ K → D.integral p f = 0 := by
  refine ⟨_, compact _ (f.hasCompactSupport.image Q.continuous), ?_⟩
  intro p hp
  let y := L.L.ambient p
  have hz : weightedOrbit (rationalTwist X.α) y.val (X.D.le y) X.D.ω f = 0 := by
    unfold weightedOrbit
    split
    · funext q
      induction q using Quotient.inductionOn with
      | _ g =>
        have h : f ((rationalTwist X.α).conj g y.val) = 0 := by
          by_contra hn
          exact hp ⟨_, subset_tsupport _ hn, (Q.invariant g y.val).trans (factor p)⟩
        rw [descend_mk, h, mul_zero]
        rfl
    · rfl
  unfold integral arthurIntegral arthurIntegrand
  simp [hz, y] 

end ArthurData

namespace ArthurData.HeightMatch
open TraceFormula.Local
variable {H : Geometry L} {D : ArthurData.{v} L} {e : D.V ≃ₗ[ℝ] H.V} {c : ℝ≥0}
  (B : D.HeightMatch H e c)
include B

private theorem weight_eq (g : rationalPoints X.G) :
    arthurWeight H.dV (fun i => -H.D.height i g) =
      ((c : ℝ) * Real.log (LocalField.residueCardinality F : ℝ) ^ Module.finrank ℝ D.V) * arthurWeight D.volume
        (fun a : D.fixed => D.vertex g a - D.chambers.vertex D.project g 0) := by
  have hl : 0 < Real.log (LocalField.residueCardinality F : ℝ) :=
    Real.log_pos (by exact_mod_cast LocalField.residueCardinality_gt_one F)
  have ht := weightTransport D.volume H.dV e c B.positive B.measure _ hl 0 (D.vertex g)
  simp only [zero_add] at ht
  simp only [sub_eq_neg_add, arthurWeight_add_const]
  unfold arthurWeight at ht ⊢
  rw [B.heights]
  exact ht

private def across (D : ArthurData.{v} L) (x : Regular X.α)
    (f : HarmonicAnalysis.SchwartzBruhat (rationalPoints X.G)) : ℂ :=
  sqrtDiscriminant X.α x.val *
    ∫ q : LeftQuotient (neutralPoints (X.D.model x).i),
      (arthurWeight D.volume (fun a : D.fixed =>
        D.vertex q.out a - D.chambers.vertex D.project q.out 0) : ℂ) *
      weightedOrbit (rationalTwist X.α) x.val (X.D.le x) X.D.ω f q ∂(X.D.neutral x).ν

private theorem raw_eq (h : H.Equi) (p : L.L.regular) (f : X.tests.Test) :
    H.raw h p f = (((c : ℝ) * Real.log (LocalField.residueCardinality F : ℝ) ^ Module.finrank ℝ D.V : ℝ) : ℂ) * D.integral p f := by
  have hx : H.ambient p = L.L.ambient p := by
    apply Subtype.ext
    change H.D.point p.val.val = L.L.chart.j p.val.val
    rw [ParabolicHeights.point, H.base]
  change H.raw h p f = (((c : ℝ) * Real.log (LocalField.residueCardinality F : ℝ) ^ Module.finrank ℝ D.V : ℝ) : ℂ) * across D (L.L.ambient p) f
  rw [← hx]
  unfold Geometry.raw ParabolicHeights.semisimpleJ across
  rw [mul_left_comm (((c : ℝ) * Real.log (LocalField.residueCardinality F : ℝ) ^ Module.finrank ℝ D.V : ℝ) : ℂ)]
  apply congrArg (sqrtDiscriminant X.α (H.D.point p.val.val) * ·)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  unfold ParabolicHeights.density
  rw [← Quotient.out_eq q]
  unfold ParabolicHeights.orbitWeight
  rw [descend_mk]
  simp only [Quotient.out_eq, B.weight_eq, Complex.ofReal_mul]
  exact mul_comm _ _ |>.trans (mul_assoc _ _ _)

end ArthurData.HeightMatch

theorem twistedArthur : TwistedArthurStatement.{v,z,w} := by
  intro F _ _ _ _ _ X M L D
  refine ⟨D.volume_eq, D.converges, ?_, fun H h e c B => B.raw_eq h, ?_⟩
  refine ⟨fun p => sqrtDiscriminant X.α (L.L.ambient p).val •
    integrateForms (X.D.neutral (L.L.ambient p)).ν (D.restriction p) (D.converges p),
    fun _ _ => rfl⟩
  intro T _ U _ P Q r h he f
  obtain ⟨K, hk, hv⟩ := D.outside P Q r h he f
  refine ⟨K, hk, fun p hp => ⟨hv p hp, ?_⟩⟩
  intro H eq e c B
  exact (B.raw_eq eq p f).trans (by rw [hv p hp, mul_zero])

end Langlands.Stabilization.Local.Twisted
