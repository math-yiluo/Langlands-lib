import Langlands.Stabilization.Local.InductionEntries
import Langlands.HarmonicAnalysis.SchwartzBruhatProduct
import Langlands.Representation.Hecke.CommonInvarianceProof
import Langlands.Stabilization.Local.Weighted.TwistedHeight
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-! # The unipotent entries of the twisted induction kernel -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal Classical

namespace Langlands.Stabilization.Local.InductionEntries

open GroupScheme Endoscopy.SimultaneousTransfer HarmonicAnalysis Hecke.TestFunction
open Langlands.AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (L : SourceLevi X M)

local notation "α" => rationalPoints.mapEquiv X.α

private theorem ad (m : rationalPoints M.G) (u : L.L.chart.U) :
    (L.L.chart.adU m u).val * L.L.chart.j m = L.L.chart.j m * α u.val := by
  rw [L.L.chart.restrict]
  exact ((rationalTwist X.α).chart (L.L.chart.j m)).apply_symm_apply
    ((rationalTwist X.α).right (L.L.chart.j m) u.val)

private theorem ad_symm (m : rationalPoints M.G) (a : L.L.chart.U) :
    L.L.chart.j m * α ((L.L.chart.adU m).symm a).val = a.val * L.L.chart.j m := by
  rw [← ad L, ContinuousMulEquiv.apply_symm_apply]

private theorem left (b m : rationalPoints M.G) : L.L.chart.j (b * m) = L.L.chart.i b * L.L.chart.j m :=
  L.L.chart.left b m

private theorem ad_mul (b m : rationalPoints M.G) :
    L.L.chart.adU (b * m) = ((L.L.chart.adU m).trans (L.L.chart.adU 1).symm).trans (L.L.chart.adU b) := by
  ext u : 1
  apply Subtype.ext
  change (L.L.chart.adU (b * m) u).val = (L.L.chart.adU b ((L.L.chart.adU 1).symm (L.L.chart.adU m u))).val
  have hj : L.L.chart.j b = L.L.chart.i b * L.L.chart.j 1 := by simpa only [mul_one] using left L b 1
  have he : (L.L.chart.adU b ((L.L.chart.adU 1).symm (L.L.chart.adU m u))).val * L.L.chart.i b =
      L.L.chart.i b * (L.L.chart.adU m u).val := by
    apply mul_right_cancel (b := L.L.chart.j 1)
    rw [mul_assoc, ← hj, ad L, hj, mul_assoc, ad_symm L, mul_assoc]
  apply mul_right_cancel (b := L.L.chart.j (b * m))
  rw [ad L, left L, ← mul_assoc _ (L.L.chart.i b), he, mul_assoc, mul_assoc, ad L]

private local instance compactU : LocallyCompactSpace L.L.chart.U :=
  L.L.chart.closed.locallyCompactSpace

private theorem root_sq (m : rationalPoints M.G) :
    mulEquivHaarChar (L.L.chart.adU m) = L.L.chart.root m ^ 2 := by
  have : SecondCountableTopology L.L.chart.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have h : L.L.chart.root m ^ 2 • L.L.chart.du.map (L.L.chart.adU m) = L.L.chart.du := by
    change ((↑(L.L.chart.root m ^ 2) : ℝ≥0∞) • L.L.chart.du.map (L.L.chart.adU m)) = L.L.chart.du
    rw [L.L.chart.modulus, ENNReal.coe_pow, smul_smul, ENNReal.mul_inv_cancel, one_smul]
    · exact pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (L.L.chart.positive m).ne')
    · exact ENNReal.pow_ne_top (by simp)
  obtain ⟨s, hs, hns⟩ := exists_compact_mem_nhds (1 : L.L.chart.U)
  let ν := L.L.chart.du.map (L.L.chart.adU m)
  have hn : ν s ≠ 0 := (ν.measure_pos_of_mem_nhds hns).ne'
  have e := congrArg (fun d : Measure L.L.chart.U => d s)
    ((mulEquivHaarChar_smul_map L.L.chart.du (L.L.chart.adU m)).trans h.symm)
  apply ENNReal.coe_injective
  exact (ENNReal.mul_left_inj hn hs.measure_lt_top.ne).mp e

private theorem root_mul (b m : rationalPoints M.G) :
    (L.L.chart.root (b * m) : ℂ) = ((L.L.chart.root b : ℂ) / (L.L.chart.root 1 : ℂ)) * L.L.chart.root m := by
  have : SecondCountableTopology L.L.chart.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  suffices h : L.L.chart.root (b * m) = L.L.chart.root b / L.L.chart.root 1 * L.L.chart.root m by exact_mod_cast h
  apply (pow_left_inj₀ (by exact zero_le) (by exact zero_le) (by decide : 2 ≠ 0)).mp
  rw [← root_sq L, ad_mul L, mulEquivHaarChar_trans, mulEquivHaarChar_trans,
    mulEquivHaarChar_symm, root_sq L, root_sq L, root_sq L, mul_pow, div_pow, div_eq_mul_inv]
  simp only [mul_left_comm, mul_comm]

variable (f : SchwartzBruhat (rationalPoints X.G))

private theorem entries : ∃! B, Values L f B := by
  let i (x : rationalPoints X.G) (k : L.L.chart.K) (q : rationalPoints M.G × L.L.chart.U) :=
    x⁻¹ * (L.L.chart.j q.1 * α (q.2.val * k.val))
  have hi (x k) : Topology.IsClosedEmbedding (i x k) := by
    let e := (Homeomorph.mulRight (α k.val)).trans (Homeomorph.mulLeft x⁻¹)
    have he : i x k = e ∘ (fun q : rationalPoints M.G × L.L.chart.U =>
        (rationalTwist X.α).right (L.L.chart.j q.1) q.2.val) := by
      funext q
      change x⁻¹ * (L.L.chart.j q.1 * α (q.2.val * k.val)) = x⁻¹ * (L.L.chart.j q.1 * α q.2.val * α k.val)
      rw [map_mul, mul_assoc]
    rw [he]
    exact e.isClosedEmbedding.comp L.L.chart.product
  let g (x k) : SchwartzBruhat (rationalPoints M.G × L.L.chart.U) :=
    ⟨f ∘ i x k, f.locallyConstant.comp_continuous (hi x k).continuous,
      f.hasCompactSupport.comp_isClosedEmbedding (hi x k)⟩
  let p (x k) := SchwartzBruhat.partialIntegral (g x k) L.L.chart.du
  let B (x k) : SchwartzBruhat (rationalPoints M.G) :=
    ⟨(fun m => (L.L.chart.root m : ℂ)) * (p x k).val,
      (L.L.chart.smooth.comp (fun y => (y : ℂ))).comp₂ (p x k).locallyConstant (· * ·),
      (p x k).hasCompactSupport.mul_left⟩
  refine ⟨B, fun _ _ _ => rfl, ?_⟩
  intro B' h
  funext x k
  exact Subtype.ext (funext (h x k))

variable (B : rationalPoints X.G → L.L.chart.K → SchwartzBruhat (rationalPoints M.G))
  (h : Values L f B)

include h in
private theorem level :
    ∃ J : OpenSubgroup (rationalPoints X.G), IsCompact (J : Set (rationalPoints X.G)) ∧
      (∀ x k g, g ∈ J → B (x * g) k = B x k) ∧
      (∀ x k (g : L.L.chart.K), g.val ∈ J → B x (k * g) = B x k) := by
  obtain ⟨D, -, -, hd⟩ := commonCompactOpenBiInvariance (rationalPoints X.G) {f} ⊤
  let U := OpenSubgroup.comap (rationalPoints.map X.α.hom)
    (continuous_rationalPointMap F X.α.hom.hom.hom) D
  obtain ⟨J, hJ, hcomp, hj⟩ := commonCompactOpenBiInvariance (rationalPoints X.G) {f} U
  have hl := (hj f (Finset.mem_singleton_self f)).1
  have hr := (hd f (Finset.mem_singleton_self f)).2
  refine ⟨J, hcomp, ?_, ?_⟩
  · intro x k g hg
    apply Subtype.ext
    funext m
    rw [h, h]
    congr 1
    apply integral_congr_ae
    filter_upwards with u
    rw [mul_inv_rev, mul_assoc]
    exact hl ⟨g⁻¹, J.inv_mem hg⟩ _
  · intro x k g hg
    apply Subtype.ext
    funext m
    rw [h, h]
    congr 1
    apply integral_congr_ae
    filter_upwards with u
    change f (x⁻¹ * (L.L.chart.j m * α (u.val * (k.val * g.val)))) =
      f (x⁻¹ * (L.L.chart.j m * α (u.val * k.val)))
    rw [← mul_assoc u.val, map_mul, ← mul_assoc (L.L.chart.j m), ← mul_assoc x⁻¹]
    have hg' : α g.val ∈ D := hJ hg
    exact hr ⟨α g.val, hg'⟩ (x⁻¹ * (L.L.chart.j m * α (u.val * k.val)))

include h in
private theorem covariance (b : rationalPoints M.G) (a : L.L.chart.U) (x k m) :
    B (L.L.chart.i b * a.val * x) k (b * m) =
      ((L.L.chart.root b : ℂ) / (L.L.chart.root 1 : ℂ)) * B x k m := by
  rw [h, h, root_mul L, ← mul_assoc]
  congr 1
  let t := (L.L.chart.adU m).symm a⁻¹
  let d (u : L.L.chart.U) := f (x⁻¹ * (L.L.chart.j m * α (u.val * k.val)))
  refine Eq.trans ?_ (integral_mul_left_eq_self («μ» := L.L.chart.du) d t)
  apply integral_congr_ae
  filter_upwards with u
  change f ((L.L.chart.i b * a.val * x)⁻¹ * (L.L.chart.j (b * m) * α (u.val * k.val))) =
    f (x⁻¹ * (L.L.chart.j m * α (t.val * u.val * k.val)))
  have ht : L.L.chart.j m * α t.val = a.val⁻¹ * L.L.chart.j m := ad_symm L m a⁻¹
  rw [left L, mul_assoc t.val, map_mul α t.val, ← mul_assoc (L.L.chart.j m), ht]
  group

include h in
private theorem diagonal (m : rationalPoints M.G) :
    L.L.chart.constant X.D.ω f m =
      ∫ k : L.L.chart.K, (X.D.ω k.val : ℂ) * B k.val k m ∂L.L.chart.dk := by
  have : SecondCountableTopology L.L.chart.U :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology L.L.chart.K :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : CompactSpace L.L.chart.K := isCompact_iff_compactSpace.mp L.L.chart.compact
  rw [ParabolicChart.constant, integral_prod_symm _
    (L.L.chart.integrable_constant X.D.ω X.D.continuous f m), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  rw [h, mul_left_comm (X.D.ω k.val : ℂ), integral_const_mul]
  apply congrArg ((L.L.chart.root m : ℂ) * ·)
  apply congrArg ((X.D.ω k.val : ℂ) * ·)
  apply integral_congr_ae
  filter_upwards with u
  change f ((k.val⁻¹ * (L.L.chart.j m * α u.val)) * α k.val) =
    f (k.val⁻¹ * (L.L.chart.j m * α (u.val * k.val)))
  rw [map_mul, mul_assoc, mul_assoc]

theorem inductionEntries : Statement := by
  intro F _ _ _ _ _ X M L f
  exact ⟨root_mul L, entries L f, fun B h =>
    ⟨level L f B h, covariance L f B h, diagonal L f B h⟩⟩

end Langlands.Stabilization.Local.InductionEntries
