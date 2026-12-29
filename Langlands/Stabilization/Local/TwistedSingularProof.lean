import Langlands.Stabilization.Local.TwistedSingular
import Langlands.Stabilization.Local.TwistedPerturbationProof
import Langlands.Stabilization.Local.Weighted.TwistedHeightProof

/-! # The modified family on central perturbations and the height action -/

noncomputable section
open Filter Topology Classical MeasureTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local
open Langlands.Stabilization.Local.Weighted HarmonicAnalysis GMFamily QuotientIntegration
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {L : SourceLevi X M} {p : rationalPoints M.G}

namespace PointPerturbation
variable (A : PointPerturbation.{w} L p) (Q : ArthurCorrection A.jordan A.R A.a)

private abbrev coeff (t : Torus F A.T) (l : leviSpaces A.R A.a) :=
  leviCorrection A.R A.a l.val (A.modifiedFamily Q t)

private theorem indexing (f : X.tests.Test) (t : Torus F A.T) :
    correctedSum A.R A.a (A.modifiedFamily Q) (A.level f) t = A.sum (A.coeff Q) f t := by
  unfold correctedSum sum
  rw [← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun l _ => by simp only [level, dite_eq_left l.property, coeff]

private theorem scalar_limit (h : A.Converges Q) (f : SchwartzBruhat (rationalPoints X.G)) :
    Tendsto (A.sum (A.coeff Q) f) (𝓝[A.directions] 1) (𝓝 (A.modifiedValue Q f)) := by
  let := A.approach
  obtain ⟨z, hz⟩ := h.2 f
  unfold modifiedValue correctedLimit
  rw [hz.limUnder_eq]
  exact hz.congr fun t => A.indexing Q f t

private theorem sum_add (h : A.Converges Q) (f g : SchwartzBruhat (rationalPoints X.G)) :
    A.modifiedValue Q (f + g) = A.modifiedValue Q f + A.modifiedValue Q g := by
  let := A.approach
  refine tendsto_nhds_unique (A.scalar_limit Q h (f + g))
    (((A.scalar_limit Q h f).add (A.scalar_limit Q h g)).congr' ?_)
  filter_upwards [h.1 f, h.1 g] with t hf hg
  unfold sum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have he : A.D.density X.D.ω A.C (f + g : SchwartzBruhat _) t l =
      fun q => A.D.density X.D.ω A.C f t l q + A.D.density X.D.ω A.C g t l q := by
    funext q
    unfold TraceFormula.Local.ArthurData.density
    rw [← add_mul]
    exact congrArg (· * _) (congrFun (map_add (weightedRestriction (rationalTwist X.α)
      _ (A.D.perturbation_le A.C t) X.D.ω) f g) q)
  unfold TraceFormula.Local.ArthurData.perturbedJ
  rw [he, integral_add (hf l) (hg l), mul_add, mul_add]

private theorem sum_smul (h : A.Converges Q) (c : ℂ) (f : SchwartzBruhat (rationalPoints X.G)) :
    A.modifiedValue Q (c • f) = c * A.modifiedValue Q f := by
  let := A.approach
  refine tendsto_nhds_unique (A.scalar_limit Q h (c • f))
    (((A.scalar_limit Q h f).const_mul c).congr ?_)
  intro t
  unfold sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have he : A.D.density X.D.ω A.C (c • f : SchwartzBruhat _) t l =
      fun q => c * A.D.density X.D.ω A.C f t l q := by
    funext q
    unfold TraceFormula.Local.ArthurData.density
    rw [← mul_assoc]
    exact congrArg (· * _) (congrFun (map_smul (weightedRestriction (rationalTwist X.α)
      _ (A.D.perturbation_le A.C t) X.D.ω) c f) q)
  unfold TraceFormula.Local.ArthurData.perturbedJ
  rw [he, integral_const_mul, mul_left_comm c, mul_left_comm c]

private theorem sum_cut (h : A.Converges Q) (b : HeightImage X.α → ℂ)
    (f : SchwartzBruhat (rationalPoints X.G)) :
    A.modifiedValue Q ((twistedHeight X.α).compactCut b f) =
      b ((twistedHeight X.α).height (L.L.chart.j p)) * A.modifiedValue Q f := by
  let := A.approach
  refine tendsto_nhds_unique (A.scalar_limit Q h _)
    (((A.scalar_limit Q h f).const_mul _).congr' ?_)
  have ht : Tendsto (fun t => A.D.A.point (A.D.cen t * p))
      (𝓝[A.directions] 1) (𝓝 (L.L.chart.j p)) := by
    unfold ParabolicHeights.point
    rw [A.base]
    have hc : Continuous (fun t => L.L.chart.j (A.D.cen t * p)) :=
      L.L.chart.continuous_j.comp (A.D.continuous_cen.mul continuous_const)
    simpa only [map_one, one_mul] using (hc.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := A.directions))
  have hl : IsLocallyConstant (twistedHeight X.α).height :=
    (twistedHeight X.α).loc.comp ((twistedHeight X.α).origin + ·)
  filter_upwards [ht.eventually ((IsLocallyConstant.iff_eventually_eq _).mp hl
    (L.L.chart.j p))] with t ht
  unfold sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  let c := b ((twistedHeight X.α).height (L.L.chart.j p))
  have he : A.D.density X.D.ω A.C ((twistedHeight X.α).compactCut b f) t l =
      fun q => c * A.D.density X.D.ω A.C f t l q := by
    funext q
    unfold TraceFormula.Local.ArthurData.density weightedOrbit
    rw [← mul_assoc]
    congr 1
    split
    · induction q using Quotient.inductionOn with
      | _ x =>
        rw [descend_mk, descend_mk]
        let y := A.D.A.point (A.D.cen t * p)
        change (X.D.ω x : ℂ) * (b ((twistedHeight X.α).height ((rationalTwist X.α).conj x y)) *
          f ((rationalTwist X.α).conj x y)) = _
        rw [twistedHeight_conj, show (twistedHeight X.α).height y = _ from ht, mul_left_comm]
    · exact (mul_zero _).symm
  unfold TraceFormula.Local.ArthurData.perturbedJ
  rw [he, integral_const_mul, mul_left_comm c, mul_left_comm c]

end PointPerturbation

theorem twistedSingular : TwistedSingularStatement.{w} := by
  intro F _ _ _ _ _ X M L
  constructor
  · intro p A Q
    refine ⟨A.indexing Q, fun h => ?_⟩
    let J : Distribution (rationalPoints X.G) :=
      { toFun := fun f => A.modifiedValue Q f
        map_add' := A.sum_add Q h
        map_smul' := A.sum_smul Q h }
    exact ⟨J, ⟨fun _ => rfl, A.sum_cut Q h⟩, fun _ hu => LinearMap.ext hu.1⟩
  · intro f
    obtain ⟨Ω, hΩ, hv⟩ := twistedPerturbation.{w}.1 L f
    refine ⟨Ω, hΩ, fun p hp A Q => ?_⟩
    let := A.approach
    have hz := (hv {p} (Set.disjoint_singleton_left.mpr hp) p
      (subset_closure (Set.mem_singleton p)) A).2.1 (A.coeff Q)
    exact (hz.congr (fun t => (A.indexing Q f t).symm)).limUnder_eq

end Langlands.Stabilization.Local.Twisted
