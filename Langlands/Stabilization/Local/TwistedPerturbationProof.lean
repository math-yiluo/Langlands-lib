import Langlands.Stabilization.Local.TwistedPerturbation
import Langlands.Stabilization.Local.TwistedReductionProof

/-! # Compact support before taking the singular limit -/

noncomputable section
open Filter Topology Classical AlgebraicGeometry
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm TraceFormula.Local MeasureTheory HarmonicAnalysis
open CompactSystem Weighted GMFamily QuotientIntegration
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}

omit [CharZero F] in
theorem closure_avoids_conjugate {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {α : CategoryTheory.Iso G G}
    {O K Ω : Set (rationalPoints G)} (hK : K ⊆ interior Ω)
    (hO : Disjoint O (saturation (Conjugators (rationalTwist α)) Ω))
    {p : rationalPoints G} (hp : p ∈ closure O) (x : rationalPoints G)
    (y : rationalPoints G) (hy : y ∈ K) (he : p = (rationalTwist α).conj x y) : False := by
  have hc : Continuous ((rationalTwist α).conj x⁻¹) := by
    change Continuous (fun z => (x⁻¹)⁻¹ * z * rationalPoints.map α.hom x⁻¹)
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hm : p ∈ (rationalTwist α).conj x⁻¹ ⁻¹' interior Ω := by
    rw [Set.mem_preimage, he, ParabolicChart.conj_inv_conj]
    exact hK hy
  obtain ⟨z, hz, ho⟩ := mem_closure_iff.mp hp _ (isOpen_interior.preimage hc) hm
  apply Set.disjoint_left.mp hO ho
  refine ⟨MulOpposite.op x, _, interior_subset hz, ?_⟩
  exact (show (rationalTwist α).conj x ((rationalTwist α).conj x⁻¹ z) = z by
    simpa only [inv_inv] using ParabolicChart.conj_inv_conj (rationalTwist α) x⁻¹ z).symm

private theorem bound (L : SourceLevi X M) (f : X.tests.Test) :
    ∃ Ω : Set (rationalPoints M.G), IsCompact Ω ∧
      ∀ O, Disjoint O (saturation (Conjugators (rationalTwist M.α)) Ω) →
      ∀ p ∈ closure O, ∀ A : PointPerturbation.{w} L p,
        ∀ᶠ t in 𝓝 (1 : Torus F A.T), ∀ l,
          A.D.perturbedJ A.jordan A.C A.measure X.D.ω f t l = 0 := by
  let u : SchwartzBruhat (rationalPoints X.G) := f
  obtain ⟨K, hK, hred⟩ := (twistedReduction.2 L).1
    (tsupport (u : rationalPoints X.G → ℂ)) u.hasCompactSupport
  obtain ⟨V, hV, hv⟩ := exists_compact_mem_nhds (1 : rationalPoints M.G)
  have hk := (hV.prod hK).image
    (show Continuous (fun z : rationalPoints M.G × rationalPoints M.G => z.1⁻¹ * z.2) from
      continuous_fst.inv.mul continuous_snd)
  obtain ⟨Ω, hΩ, hsub⟩ := exists_compact_superset hk
  refine ⟨Ω, hΩ, fun O ho p hp A => ?_⟩
  have ht : Tendsto A.D.cen (𝓝 1) (𝓝 1) := by
    simpa only [map_one] using A.D.continuous_cen.tendsto 1
  filter_upwards [ht hv] with t htv
  have hn (g : rationalPoints X.G) :
      u ((rationalTwist X.α).conj g (A.D.A.point (A.D.cen t * p))) = 0 := by
    rw [ParabolicHeights.point, A.base]
    by_contra h
    obtain ⟨x, y, hy, he⟩ := hred _ g (subset_tsupport _ h)
    change A.D.cen t * p = (rationalTwist M.α).conj (MulOpposite.unop x) y at he
    apply closure_avoids_conjugate hsub ho hp (MulOpposite.unop x) (A.D.cen t⁻¹ * y)
    · exact ⟨(A.D.cen t, y), ⟨htv, hy⟩, by simp only [map_inv]⟩
    · rw [A.D.conj_cen_mul, ← he, map_inv, inv_mul_cancel_left]
  intro l
  unfold TraceFormula.Local.ArthurData.perturbedJ
  refine mul_eq_zero_of_right _ ?_
  apply integral_eq_zero_of_ae
  filter_upwards with q
  unfold TraceFormula.Local.ArthurData.density weightedOrbit
  split
  · induction q using Quotient.inductionOn with
    | _ x =>
      rw [descend_mk]
      exact mul_eq_zero_of_left (mul_eq_zero_of_right _ (hn x)) _
  · exact zero_mul _

omit [CharZero F] in
private theorem sum_zero {L : SourceLevi X M} {p : rationalPoints M.G}
    (f : X.tests.Test) (A : PointPerturbation.{w} L p)
    (h : ∀ᶠ t in 𝓝 (1 : Torus F A.T), ∀ l,
      A.D.perturbedJ A.jordan A.C A.measure X.D.ω f t l = 0)
    (c : Torus F A.T → leviSpaces A.R A.a → ℂ) :
    Tendsto (A.sum c f) (𝓝[offRootWalls A.R A.a F A.D.χ] 1) (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
  simp only [PointPerturbation.sum, ht, mul_zero, Finset.sum_const_zero]

theorem twistedPerturbation : TwistedPerturbationStatement.{w} := by
  intro F _ _ _ _ _ M
  constructor
  · intro X L f
    obtain ⟨Ω, hΩ, hb⟩ := bound.{w} L f
    refine ⟨Ω, hΩ, fun O ho p hp A => ?_⟩
    have h := hb O ho p hp A
    refine ⟨h, sum_zero f A h, fun Q => ?_⟩
    let := A.approach
    exact (sum_zero f A h (fun t l => leviCorrection A.R A.a l.val
      (A.D.arthurFamily Q t))).limUnder_eq
  · intro N _ _ G L I h S cI recu g f
    let D := {z : sourceGeom M × Set (rationalPoints M.G) // Carried (M := M) z.1 z.2}
    have hs := CompactSystem.support S (Conjugators (rationalTwist M.α))
      (fun d : D => d.val.2) (fun d g => (I g).J d.val.1) (fun d => cI d.val.1)
      (fun d => recu d.val.1)
    have hj : ∀ i, SupportedOnCompact (Conjugators (rationalTwist M.α))
        (fun d : D => d.val.2) (fun d x => (I i).J d.val.1 x) := by
      intro i x
      obtain ⟨Ω, hΩ, hb⟩ := bound.{w} (L i) x
      refine ⟨Ω, hΩ, fun d hd => ?_⟩
      have he := h i d.val.1 d.val.2 d.property
      change d.val.1 ∈ LinearMap.ker ((I i).J.flip x)
      refine (Submodule.span_le.mpr ?_) he
      rintro e ⟨p, hp, A, c, he⟩
      let := A.approach
      exact tendsto_nhds_unique (he x) (sum_zero x A (hb _ hd p hp A) c)
    obtain ⟨Ω, hΩ, hv⟩ := hs hj g f
    exact ⟨Ω, hΩ, fun d O hO => hv ⟨(d, O), hO⟩⟩

end Langlands.Stabilization.Local.Twisted
