import Langlands.Endoscopy.GlobalPacket.Exhaustion.HeckeEquivalence
import Langlands.Endoscopy.GlobalPacket.Exhaustion.OrdinaryDetectionProof

/-! # From the discrete fibre character to a symmetric Hecke isometry -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

universe u v w r

namespace HeckeComparison

section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : Type} [AddCommGroup P] [Module ℂ P]
    {I : Type v} {K : I → Type w} [∀ i, NormedAddCommGroup (K i)]
    [∀ i, InnerProductSpace ℂ (K i)] [∀ i, CompleteSpace (K i)]

private theorem compare (hm : TraceMatchStatement.{0,max v w})
    (he : TraceEquivalenceStatement.{0,max v w}) (hs : SumEquivalenceStatement.{0,v,w})
    (R : P →ₗ[ℂ] (H →L[ℂ] H)) (T : ∀ i, P →ₗ[ℂ] (K i →L[ℂ] K i))
    (hmul : ∀ f g, ∃ h, R h = R f * R g ∧ ∀ i, T i h = T i f * T i g)
    (hstar : ∀ f, ∃ h, R h = star (R f) ∧ ∀ i, T i h = star (T i f))
    (htr : ∀ f, IsTraceClass (R f) ∧ HasSum (fun i => operatorTrace (T i f)) (operatorTrace (R f)))
    (ht : ∀ i f, IsTraceClass (T i f))
    (hb : ∀ f, ∃ C : ℝ, ∀ i x, ‖T i f x‖ ≤ C * ‖x‖)
    (hl : ∀ x, (∀ f, R f x = 0) → x = 0)
    (hr : ∀ i x, (∀ f, T i f x = 0) → x = 0) :
    ∃ e : H ≃ₗᵢ[ℂ] lp K 2, ∀ f x i, e (R f x) i = T i f (e x i) := by
  let F := fun f => (R f, fun i => T i f)
  let A : NonUnitalStarSubalgebra ℂ ((H →L[ℂ] H) × (∀ i, K i →L[ℂ] K i)) :=
    { carrier := Set.range F
      zero_mem' := ⟨0, Prod.ext (map_zero R) (funext fun i => map_zero (T i))⟩
      add_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
        exact ⟨f + g, Prod.ext (map_add R f g) (funext fun i => map_add (T i) f g)⟩
      smul_mem' := by
        rintro z _ ⟨f, rfl⟩
        exact ⟨z • f, Prod.ext (map_smul R z f) (funext fun i => map_smul (T i) z f)⟩
      mul_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
        obtain ⟨h, hR, hT⟩ := hmul f g
        exact ⟨h, Prod.ext hR (funext hT)⟩
      star_mem' := by
        rintro _ ⟨f, rfl⟩
        obtain ⟨h, hR, hT⟩ := hstar f
        exact ⟨h, Prod.ext hR (funext hT)⟩ }
  have mem (f : P) : F f ∈ A := ⟨f, rfl⟩
  obtain ⟨e, h⟩ := hs hm he H I K A (by rintro _ ⟨f, rfl⟩; exact hb f)
    (by rintro _ ⟨f, rfl⟩; exact ⟨(htr f).1, fun i => ht i f, (htr f).2⟩)
    (fun x hx => hl x fun f => hx _ (mem f)) (fun i x hx => hr i x fun f => hx _ (mem f))
  exact ⟨e, fun f => h _ (mem f)⟩

end

section

variable {G : Type} [Group G] [MeasurableSpace G] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m : Measure G) (P : Submodule ℂ (G → ℂ)) (hi : ∀ f : P, Integrable f.val m)
    (ρ : G →* (H →L[ℂ] H)) (hn : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hmeas : ∀ x, AEStronglyMeasurable (fun g => ρ g x) m)

private def integrated : P →ₗ[ℂ] (H →L[ℂ] H) where
  toFun f := integratedIsometricAction m ρ hn hmeas f.val (hi f)
  map_add' f g := integratedIsometricAction_add m ρ hn hmeas _ _ (hi f) (hi g)
  map_smul' z f := by
    apply ContinuousLinearMap.ext
    intro x
    change (∫ g, (z • f.val) g • ρ g x ∂m) = z • ∫ g, f.val g • ρ g x ∂m
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, integral_smul]

private def compress (W : Submodule ℂ H) [CompleteSpace W] (L : P →ₗ[ℂ] (H →L[ℂ] H)) :
    P →ₗ[ℂ] (W →L[ℂ] W) where
  toFun f := summandCompression W (L f)
  map_add' f g := by
    simp only [map_add, summandCompression, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add]
  map_smul' z f := by
    simp only [map_smul, RingHom.id_apply, summandCompression, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul]

omit [CompleteSpace H] in
private theorem compressed_zero (W : Submodule ℂ H) [CompleteSpace W] (x : W) (T : H →L[ℂ] H)
    (hx : summandCompression W T x = 0) (he : ‖x.val - T x.val‖ < ‖x.val‖) : False := by
  have h := W.norm_orthogonalProjectionOnto_apply_le (x.val - T x.val)
  rw [map_sub, show W.orthogonalProjectionOnto (T x.val) = 0 from hx, sub_zero,
    W.norm_orthogonalProjectionOnto_apply x.property] at h
  exact he.not_ge h

end

end HeckeComparison

open HeckeComparison

theorem heckeEquivalence : HeckeEquivalenceStatement.{u,v,w,r} := by
  intro hm he hs F _ _ X _ _ D Q q t c σ I π J V k R ha hn hmul hstar htr
  let vol : Measure (AdelicGroupPoints F X.G) := Measure.haar
  let P := X.D.symmetric σ
  have hi (f : P) : Integrable f.val vol := D.test ⟨f.val, f.property.1⟩
  have hc (i : I) (x : (π i).V) : Continuous fun g => (π i).π g x :=
    (π i).continuous.comp (continuous_id.prodMk continuous_const)
  have hmeas (i : I) (x : (π i).V) : AEStronglyMeasurable (fun g => (π i).π g x) vol :=
    (hc i x).aestronglyMeasurable
  let T := fun i => integrated vol P hi (π i).π (hn i) (hmeas i)
  have ht (i : I) (f : P) : T i f = (π i).act f :=
    ContinuousLinearMap.ext fun x => ((π i).integrated f x).symm
  let ρ := canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} D.reductive
  let n := norm_canonicalL2RightAction D.reductive
  let W := SelectedTrace.space (D.parts q t c)
  let L := compress P W (integrated vol P hi (boundedAction ρ n) n (CanonicalSelectedTrace.orbit D.reductive))
  have hL (f : P) : L f = R f := by
    change summandCompression W (SelectedTrace.action ρ n vol
      (CanonicalSelectedTrace.orbit D.reductive) f.val (hi f)) = _
    rw [CanonicalSelectedTrace.action_eq]
    rfl
  have hh := compare (K := fun i => (π i).V) hm he hs L T
    (by simpa only [hL, ht] using hmul) (by simpa only [hL, ht] using hstar)
    (by simpa only [hL, ht] using htr) (fun i f => by rw [ht]; exact (π i).traceClass f)
    (fun f => ⟨∫ g, ‖f.val g‖ ∂vol, fun i x =>
      integratedIsometricActionLinear_bound vol (π i).π (hn i) (hmeas i) _ (hi f) x⟩)
  have hleft (x : W) (hx : ∀ f, L f x = 0) : x = 0 := by
    by_contra hne
    obtain ⟨j, -, hj⟩ := ha.approximate (fun j => hi (k j)) (boundedAction ρ n) n
      (CanonicalSelectedTrace.orbit D.reductive) x.val
      (continuous_canonicalL2RightAction_orbit D.reductive x.val) ∅ ‖x‖ (norm_pos_iff.mpr hne)
    exact compressed_zero W x _ (hx (k j)) hj
  have hright (i : I) (x : (π i).V) (hx : ∀ f, T i f x = 0) : x = 0 := by
    by_contra hne
    obtain ⟨j, -, hj⟩ := ha.approximate (fun j => hi (k j)) (π i).π (hn i) (hmeas i)
      x (hc i x) ∅ ‖x‖ (norm_pos_iff.mpr hne)
    change ‖x - T i (k j) x‖ < ‖x‖ at hj
    rw [hx, sub_zero] at hj
    exact (lt_irrefl _ hj)
  obtain ⟨e, h⟩ := hh hleft hright
  exact ⟨e, fun f x i => by rw [← hL, ← ht]; exact h f x i⟩

end Langlands.Endoscopy.GlobalPacket.Exhaustion
