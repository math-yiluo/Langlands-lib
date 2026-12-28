import Langlands.Endoscopy.Weighted.PositiveCompactUnit
import Langlands.Endoscopy.Weighted.PairedReductionHaarProof

/-! # Transport of positive masses from a product of two tori -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter TopologicalSpace
open scoped CategoryTheory.MonObj ValuativeRel NNReal ENNReal Topology
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted
open RationalLie Plancherel

universe t
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

private theorem maps_powerLimit (p : ℕ) {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] (f : G →* H) (hf : Continuous f) :
    Set.MapsTo f (powerLimitSet p G) (powerLimitSet p H) := by
  intro x hx
  change Tendsto (fun n : ℕ => x ^ (p ^ n)) atTop (𝓝 1) at hx
  change Tendsto (fun n : ℕ => f x ^ (p ^ n)) atTop (𝓝 1)
  simpa only [Function.comp_def, map_pow, map_one] using (hf.tendsto 1).comp hx

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
local notation "p₀" => ringChar (LocalField.ResidueField F)

private local instance (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left] :
    TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
private local instance (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left] :
    MeasurableSpace (rationalPoints T.toGrp) := borel _
private local instance (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left] :
    BorelSpace (rationalPoints T.toGrp) := ⟨rfl⟩
private local instance (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left]
    [LocallyOfFiniteType T.X.hom] :
    IsTopologicalGroup (rationalPoints T.toGrp) := rationalPoint_isTopologicalGroup F T.toGrp

variable {Z W T : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffine Z.X.left] [IsAffine W.X.left] [IsAffine T.X.left]

theorem positive_mass_of_compactUnit (hT : IsTorus T.toGrp) (dt : pointMeasure T)
    [dt.IsHaarMeasure] (h : CompactUnit dt) :
    dt (torusPositive T hT : Set (rationalPoints T.toGrp)) =
      ↑((LieSumData.compactOrder T hT : ℝ≥0)⁻¹) := by
  have : Smooth T.toGrp.X.hom := hT.smooth
  let K := rationalCommonNormKernel T.toGrp
  obtain ⟨L, hc, hmax, hm⟩ := h
  have hk : IsCompact (K : Set (rationalPoints T.toGrp)) := torusNormKernelCompactness F T.toGrp hT
  have he : K = L := le_antisymm (hmax K hk)
    (compactSubgroup_le_rationalCommonNormKernel T.toGrp _ hc)
  obtain ⟨ho, -, hp, -⟩ := torusPositive_properties T hT
  have hx := Haar.relIndex_mul_measure dt K _ hk (Subgroup.isOpen_mono hp ho) ho hp
  rw [show dt (K : Set (rationalPoints T.toGrp)) = 1 by rw [he, hm]] at hx
  have hn : (LieSumData.compactOrder T hT : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (LieSumData.compactOrder_pos hT).ne'
  apply (ENNReal.mul_right_inj (ENNReal.coe_ne_zero.mpr hn) ENNReal.coe_ne_top).mp
  rw [← ENNReal.coe_mul, mul_inv_cancel₀ hn, ENNReal.coe_one, ENNReal.coe_natCast]
  exact hx

/-- A product comparison on rational points. The Haar test in `MatchesHaar`
can be on any compact open on which the map is a local isomorphism. -/
structure TorusProductHaar (Z W T : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffine Z.X.left] [IsAffine W.X.left]
    [IsAffine T.X.left] (dt : pointMeasure T) where
  f : (rationalPoints Z.toGrp × rationalPoints W.toGrp) →* rationalPoints T.toGrp
  g : rationalPoints T.toGrp →* (rationalPoints Z.toGrp × rationalPoints W.toGrp)
  cont : Continuous g
  n : ℕ
  coprime : Nat.Coprime p₀ n
  left : ∀ x, g (f x) = x ^ n
  right : ∀ y, f (g y) = y ^ n
  dz : pointMeasure Z
  dw : pointMeasure W
  [haarZ : dz.IsHaarMeasure]
  [haarW : dw.IsHaarMeasure]
  unitZ : CompactUnit dz
  unitW : CompactUnit dw
  compatible : MatchesHaar f (dz.prod dw) dt

namespace TorusProductHaar
attribute [instance] haarZ haarW
variable {dt : pointMeasure T} (M : TorusProductHaar Z W T dt)
  (hZ : IsTorus Z.toGrp) (hW : IsTorus W.toGrp) (hT : IsTorus T.toGrp)

theorem positive_bijOn :
    Set.BijOn M.f ((torusPositive Z hZ).prod (torusPositive W hW) :
      Set (rationalPoints Z.toGrp × rationalPoints W.toGrp)) (torusPositive T hT) := by
  let P := torusPositive Z hZ
  let Q := torusPositive W hW
  let R := torusPositive T hT
  have : Smooth Z.toGrp.X.hom := hZ.smooth
  have : Smooth W.toGrp.X.hom := hW.smooth
  have : Smooth T.toGrp.X.hom := hT.smooth
  let : T2Space (rationalPoints Z.toGrp) := rationalPoint_t2Space F Z.toGrp
  let : T2Space (rationalPoints W.toGrp) := rationalPoint_t2Space F W.toGrp
  let : T2Space (rationalPoints T.toGrp) := rationalPoint_t2Space F T.toGrp
  have hf := M.compatible.2.2.choose_spec.1.1
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    apply maps_powerLimit p₀ M.f hf
    exact Tendsto.prodMk_nhds
      (show Tendsto (fun i : ℕ => x.1 ^ (p₀ ^ i)) atTop (𝓝 1) from hx.1)
      (show Tendsto (fun i : ℕ => x.2 ^ (p₀ ^ i)) atTop (𝓝 1) from hx.2)
  · intro x hx y hy h
    have e := congrArg M.g h
    rw [M.left, M.left] at e
    exact Prod.ext
      ((proPPower P _ _ (torusPositive_properties Z hZ).2.1 M.coprime).injOn hx.1 hy.1
        (congrArg Prod.fst e))
      ((proPPower Q _ _ (torusPositive_properties W hW).2.1 M.coprime).injOn hx.2 hy.2
        (congrArg Prod.snd e))
  · intro y hy
    obtain ⟨z, hz, he⟩ := (proPPower R _ _ (torusPositive_properties T hT).2.1 M.coprime).surjOn hy
    have h : Tendsto (fun i : ℕ => M.g z ^ (p₀ ^ i)) atTop (𝓝 1) :=
      maps_powerLimit p₀ M.g M.cont hz
    exact ⟨M.g z, ⟨(continuous_fst.tendsto _).comp h, (continuous_snd.tendsto _).comp h⟩,
      (M.right z).trans he⟩

include M in
theorem positive_mass :
    dt (torusPositive T hT : Set (rationalPoints T.toGrp)) =
      ↑(((LieSumData.compactOrder Z hZ : ℝ≥0) * LieSumData.compactOrder W hW)⁻¹) := by
  have : Smooth Z.toGrp.X.hom := hZ.smooth
  have : Smooth W.toGrp.X.hom := hW.smooth
  have : Smooth T.toGrp.X.hom := hT.smooth
  let : T2Space (rationalPoints T.toGrp) := rationalPoint_t2Space F T.toGrp
  let : SecondCountableTopology (rationalPoints Z.toGrp) := rationalPoint_secondCountableTopology F Z.toGrp
  let : SecondCountableTopology (rationalPoints W.toGrp) := rationalPoint_secondCountableTopology F W.toGrp
  let : LocallyCompactSpace (rationalPoints W.toGrp) := rationalPoint_locallyCompactSpace F W.toGrp
  let P := torusPositive Z hZ
  let Q := torusPositive W hW
  obtain ⟨hp,hp',-⟩ := torusPositive_properties Z hZ
  obtain ⟨hq,hq',-⟩ := torusPositive_properties W hW
  have hc := (isCompact_iff_compactSpace.mpr hp'.compactSpace).prod
    (isCompact_iff_compactSpace.mpr hq'.compactSpace)
  let U : OpenSubgroup (rationalPoints Z.toGrp × rationalPoints W.toGrp) :=
    ⟨P.prod Q, hp.prod hq⟩
  have hb := M.positive_bijOn hZ hW hT
  have hi : IsCompactOpenIso M.f U :=
    ⟨M.compatible.2.2.choose_spec.1.1, hc, hb.injOn,
      hb.image_eq.symm ▸ (torusPositive_properties T hT).1⟩
  have he := (M.compatible.image_eq hi (Set.Subset.refl _)).trans (congrArg dt hb.image_eq)
  rw [← he]
  change (M.dz.prod M.dw) ((P : Set _) ×ˢ (Q : Set _)) = _
  rw [Measure.prod_prod, positive_mass_of_compactUnit hZ M.dz M.unitZ,
    positive_mass_of_compactUnit hW M.dw M.unitW, mul_inv, ENNReal.coe_mul]

end TorusProductHaar
end Langlands.Endoscopy.Weighted
