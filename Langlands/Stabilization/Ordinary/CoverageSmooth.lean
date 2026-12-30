import Langlands.Stabilization.Ordinary.CoverageProjection
import Langlands.TraceFormula.TwistedDiscrete.InfiniteHomSmooth
import Langlands.Global.AdelicCompactEnvelopingIntegral
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.InfiniteAdelicRestrictionSmooth

/-! # Smoothness of the extended projection at infinity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry Filter MeasureTheory Set Topology
open scoped CategoryTheory.MonObj Classical Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.TraceFormula.Ordinary CentralFibre

namespace Langlands.Stabilization.Ordinary.RealizedLevels.Coverage

variable {F : Type} [Field F] [NumberField F] {H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] {A : CentralDatum F H}

attribute [local instance] CentralDatum.finite
local notation "B" => AdelicGroupPoints F H
local notation "N" => kernel A.Z
local notation "Bf" => FiniteAdelicGroupPoints F H
local notation "M" => InfiniteAdelicGroupPoints F H

omit [LocallyOfFiniteType H.X.hom] in
private theorem pair_right (a : M) (b c : Bf) :
    pair F H a (b * c) = pair F H a b * ofFinite F H c := by
  rw [ofFinite_eq_pair, pair_mul, mul_one]

/-- Localize the central integral on a compact set and separate the finitely
many right cosets of the test's finite level, as in the smoothness proof for
adelic radical averages. -/
theorem average_slice {n : ℕ} (hs : SmoothOfRelativeDimension n H.X.hom)
    (g : A.D.ordinary.space) (b : Bf) :
    functionInfiniteSlice F H (average A g.val) b ∈ InfinitePlotSmoothFunctions F H := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F H hs
  let := smoothLieGroup F H hs
  let : IsManifold 𝓘(ℝ, smoothModel F n) ∞ M := smoothIsManifold F H hs
  apply (isPlotSmooth_iff_contMDiff F H hs _).mpr
  intro a₀
  obtain ⟨⟨_, hgs, L, hLo, hL⟩, hgc, _⟩ := A.D.isTest g
  obtain ⟨Cinf, hCinf, hCa₀⟩ := exists_compact_mem_nhds a₀
  let C : Set B := split F H ⁻¹' (Cinf ×ˢ {b})
  have hC : IsCompact C :=
    (split F H).toHomeomorph.isCompact_preimage.mpr (hCinf.prod isCompact_singleton)
  let S : Set N := (fun u : N => u.val.val) ⁻¹'
    ((fun p : B × B => p.1 * p.2⁻¹) '' (tsupport g.val ×ˢ C))
  have hS : IsCompact S := by
    have hcl : IsClosed (N : Set (normOneSubgroup F H)) := A.closed.preimage continuous_subtype_val
    exact hcl.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((isClosed_normOneSubgroup F H).isClosedEmbedding_subtypeVal.isCompact_preimage
        ((hgc.isCompact.prod hC).image (continuous_fst.mul continuous_snd.inv)))
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let ν := A.dz.comap (Subtype.val : S → N)
  let : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [(MeasurableEmbedding.subtype_coe hSm).comap_apply, Set.image_univ, Subtype.range_coe]
    exact hS.measure_lt_top⟩
  let : DiscreteTopology (Bf ⧸ L) := QuotientGroup.discreteTopology hLo
  have hu : Continuous (fun u : S => u.val.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  let κ : S → Bf ⧸ L := fun u => QuotientGroup.mk (finite F H u.val.val.val * b)
  have hκ : Continuous κ := QuotientGroup.continuous_mk.comp
    (((finite F H).continuous.comp hu).mul continuous_const)
  let R := ((isCompact_range hκ).finite_of_discrete).toFinset
  let χ : C(S, ℂ) := ⟨fun u => (A.ζ (inclusion A.Z u.val) : ℂ),
    continuous_subtype_val.comp (A.continuous.comp (hu.subtype_mk _))⟩
  let w (q : Bf ⧸ L) : C(S, ℂ) := ⟨fun u => (if κ u = q then 1 else 0) * χ u,
    ((continuous_of_discreteTopology (f := fun y : Bf ⧸ L => if y = q then (1 : ℂ) else 0)).comp
      hκ).mul χ.continuous⟩
  let jS : C(S, M) := ⟨fun u => infinite F H u.val.val.val, (infinite F H).continuous.comp hu⟩
  let h (q : Bf ⧸ L) (p : M × M) : ℂ := g.val (pair F H (p.2 * p.1) q.out)
  have hh (q : Bf ⧸ L) :
      ContMDiff (𝓘(ℝ, smoothModel F n).prod 𝓘(ℝ, smoothModel F n)) 𝓘(ℝ, ℂ) ∞ (h q) :=
    ((isPlotSmooth_iff_contMDiff F H hs (functionInfiniteSlice F H g.val q.out)).mp
      (hgs q.out)).comp (contMDiff_snd.mul contMDiff_fst)
  let Φ (a : M) : ℂ := ∑ q ∈ R, ∫ u, w q u * h q (a, jS u) ∂ν
  have hΦ : ContMDiff 𝓘(ℝ, smoothModel F n) 𝓘(ℝ, ℂ) ∞ Φ := by
    apply contMDiff_finsetSum
    intro q _
    simpa only [smul_eq_mul] using
      Langlands.Analysis.CompactManifoldVectorIntegral.contMDiff_weightedIntegral ν (w q) jS (hh q)
  apply (hΦ a₀).congr_of_eventuallyEq
  filter_upwards [hCa₀] with a ha
  have hm : pair F H a b ∈ C := by
    simpa only [C, mem_preimage, split_apply, infinite_pair, finite_pair, mem_prod,
      mem_singleton_iff, and_true] using ha
  have hint (q : Bf ⧸ L) : Integrable (fun u => w q u * h q (a, jS u)) ν :=
    (BoundedContinuousFunction.mkOfCompact ⟨_, (w q).continuous.mul
      ((hh q).continuous.comp (continuous_const.prodMk jS.continuous))⟩).integrable ν
  let f (u : N) := g.val (u.val.val * pair F H a b) * (A.ζ (inclusion A.Z u) : ℂ)
  have hpt (u : S) : f u.val = ∑ q ∈ R, w q u * h q (a, jS u) := by
    have hxR : κ u ∈ R := by simp only [R, Set.Finite.mem_toFinset, Set.mem_range_self]
    simp only [w, ContinuousMap.coe_mk, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      ite_eq_left hxR]
    obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul L (finite F H u.val.val.val * b)
    change _ = χ u * g.val (pair F H (infinite F H u.val.val.val * a)
      (Quotient.out (QuotientGroup.mk (finite F H u.val.val.val * b) : Bf ⧸ L)))
    rw [hl, pair_right, hL _ l.2, ← AdelicGroupPoints.pair_mul, pair_projections, mul_comm]
    rfl
  have hzero (u : N) (hu : u ∉ S) : f u = 0 := by
    apply mul_eq_zero_of_left
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hu ⟨(u.val.val * pair F H a b, pair F H a b), ⟨h, hm⟩, by simp⟩
  change (∫ u, f u ∂A.dz) = Φ a
  calc
    _ = ∫ u in S, f u ∂A.dz := (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = ∫ u : S, f u.val ∂ν := (integral_subtype_comap hSm _).symm
    _ = ∫ u : S, ∑ q ∈ R, w q u * h q (a, jS u) ∂ν := by simp_rw [hpt]
    _ = Φ a := integral_finsetSum R fun q _ => hint q

/-- Both the correction and its scalar character are smooth on archimedean
slices by automatic smoothness of continuous homomorphisms. -/
theorem Correction.full_smooth (d : Correction A) (hH : IsConnectedReductive H)
    (g : A.D.ordinary.space) (b : Bf) :
    functionInfiniteSlice F H (d.full g.val) b ∈ InfinitePlotSmoothFunctions F H := by
  obtain ⟨n, hs⟩ := hH.exists_smoothOfRelativeDimension
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F H hs
  let := smoothLieGroup F H hs
  let : IsManifold 𝓘(ℝ, smoothModel F n) ∞ M := smoothIsManifold F H hs
  let I := 𝓘(ℝ, smoothModel F n)
  let t := d.part.toMonoidHom.comp (ofInfinite F H).toMonoidHom
  have ht : Continuous t := d.part.continuous.comp (ofInfinite F H).continuous
  let j := (infinite F H).toMonoidHom.comp (A.Z.subtype.comp t)
  have hj : Continuous j := (infinite F H).continuous.comp (continuous_subtype_val.comp ht)
  have hj' : ContMDiff I I ∞ j :=
    Langlands.TraceFormula.TwistedDiscrete.MatrixRealization.contMDiff_toInfinite hH hs j hj
  let ψ := Circle.toUnits.comp ((A.ζ.comp t)⁻¹)
  have hψ : Continuous ψ := by
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    exact continuous_subtype_val.comp (A.continuous.comp ht).inv
  have hm : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => (ψ x).val) :=
    Units.contMDiff_val.comp (Langlands.LinearLieGroup.finiteDimensionalUnitHomSmooth
      (smoothModel F n) M ℂ Measure.haar ψ hψ)
  let c := d.part (ofFinite F H b)
  have hp (a : M) : d.part (pair F H a b) = t a * c := by
    change _ = d.part (ofInfinite F H a) * d.part (ofFinite F H b)
    rw [← map_mul, ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, mul_one, one_mul]
  have ha := (isPlotSmooth_iff_contMDiff F H hs _).mp (average_slice hs g b)
  let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ :=
    ⟨(((ContinuousLinearMap.mul ℝ ℂ).contDiff.contMDiff).comp contMDiff_fst).clm_apply contMDiff_snd⟩
  apply (isPlotSmooth_iff_contMDiff F H hs _).mpr
  apply ((hm.mul (contMDiff_const (c := (A.ζ c : ℂ)⁻¹))).mul
    (ha.comp (((hj'.mul (contMDiff_const (c := infinite F H c.val))).inv).mul contMDiff_id))).congr
  intro a
  have he : (d.part (pair F H a b)).val⁻¹ * pair F H a b =
      pair F H ((j a * infinite F H c.val)⁻¹ * a) b := by
    apply (split F H).injective
    rw [split_apply, split_apply]
    simp only [map_mul, map_inv, infinite_pair, finite_pair, d.arch, inv_one, one_mul]
    rw [hp, Subgroup.coe_mul, map_mul]
    rfl
  symm
  change (ψ a).val * (A.ζ c : ℂ)⁻¹ * average A g.val _ = d.full g.val (pair F H a b)
  rw [Correction.full, he, hp, map_mul, Circle.coe_mul, mul_inv]
  change ((A.ζ (t a))⁻¹ : Circle).val * _ * _ = _
  rw [Circle.coe_inv]
  rfl

end Langlands.Stabilization.Ordinary.RealizedLevels.Coverage
