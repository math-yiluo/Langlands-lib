import Langlands.Endoscopy.Weighted.CompactLieMeasure
import Langlands.Endoscopy.Weighted.PairedStableNormalizationProof
import Langlands.Endoscopy.Weighted.TorusLieMeasureProof
import Langlands.Endoscopy.Weighted.StableMeasureProof

/-! # Transport of the mass-one compact convention to a common torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure MulAction
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

private theorem compact_normalization_iff
    {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [MeasurableSpace H]
    [BorelSpace G] [BorelSpace H] (f : G ≃ₜ* H)
    (K : Subgroup G) (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G))
    (hmax : ∀ L : Subgroup G, IsCompact (L : Set G) → L ≤ K)
    (mu : Measure G) [mu.IsHaarMeasure] (hmu : mu K = 1)
    (nu : Measure H) [nu.IsHaarMeasure] :
    (∃ J : Subgroup H, IsCompact (J : Set H) ∧
      (∀ L : Subgroup H, IsCompact (L : Set H) → L ≤ J) ∧ nu J = 1) ↔ nu = mu.map f := by
  let J := K.map f.toMulEquiv.toMonoidHom
  have hj : IsCompact (J : Set H) := hc.image f.continuous
  have hpre : f.symm ⁻¹' (K : Set G) = (J : Set H) := by
    ext y
    constructor
    · intro h
      exact ⟨f.symm y, h, f.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      change f.symm (f x) ∈ K
      rwa [f.symm_apply_apply]
  have htop (L : Subgroup H) (hl : IsCompact (L : Set H)) : L ≤ J := by
    intro y hy
    have hb := hmax (L.map f.symm.toMulEquiv.toMonoidHom) (hl.image f.symm.continuous)
    exact ⟨f.symm y, hb ⟨y, hy, rfl⟩, f.apply_symm_apply y⟩
  have hf : Measurable f := f.continuous.measurable
  have hg : Measurable f.symm := f.symm.continuous.measurable
  constructor
  · rintro ⟨L, hl, hL, hnu⟩
    obtain rfl := le_antisymm (htop L hl) (hL J hj)
    let C : TopologicalSpace.PositiveCompacts G :=
      ⟨⟨K, hc⟩, by rw [ho.interior_eq]; exact ⟨1, K.one_mem⟩⟩
    have hnu' : (nu.map f.symm) C = 1 := by
      change (nu.map f.symm) (K : Set G) = 1
      rw [Measure.map_apply hg ho.measurableSet, hpre, hnu]
    have : (nu.map f.symm).IsHaarMeasure := f.symm.isHaarMeasure_map nu
    have hm : nu.map f.symm = mu := by
      change mu C = 1 at hmu
      rw [haarMeasure_unique (nu.map f.symm) C, hnu', haarMeasure_unique mu C, hmu]
    rw [← hm, Measure.map_map hf hg]
    simp only [Function.comp_def, ContinuousMulEquiv.apply_symm_apply, Measure.map_id']
  · rintro rfl
    refine ⟨J, hj, htop, ?_⟩
    rw [← hpre, Measure.map_apply hf (ho.measurableSet.preimage hg), Set.preimage_preimage]
    simpa only [ContinuousMulEquiv.symm_apply_apply, Set.preimage_id'] using hmu

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- A reduction measure gives the largest compact subgroup mass `h`. Dividing
by `h` gives the unique standard family. Returning to the reduction convention
multiplies the stabilizer measures by `h` and the class sums by `h⁻¹`. -/
theorem compactLieMeasure {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (D : LieSumData F) [T2Space D.G]
    [D.dg.Regular] [D.dg.IsMulRightInvariant]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    {X : Type*} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T)
    (hT : IsTorus T.toGrp) (f : D.TorusIdentifications T) :
    CompactLieMeasureStatement D e hT f := by
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  let : MeasurableSpace (rationalPoints T.toGrp) := borel (rationalPoints T.toGrp)
  have : Smooth T.toGrp.X.hom := hT.smooth
  let : BorelSpace (rationalPoints T.toGrp) := ⟨rfl⟩
  let : IsTopologicalGroup (rationalPoints T.toGrp) := rationalPoint_isTopologicalGroup F T.toGrp
  let : T2Space (rationalPoints T.toGrp) := rationalPoint_t2Space F T.toGrp
  let : LocallyCompactSpace (rationalPoints T.toGrp) := rationalPoint_locallyCompactSpace F T.toGrp
  let : SecondCountableTopology (rationalPoints T.toGrp) :=
    rationalPoint_secondCountableTopology F T.toGrp
  let K := Plancherel.rationalCommonNormKernel T.toGrp
  obtain ⟨hmass, hex, hc, hp, hv⟩ := reductionHaar e hT
  have ho := Subgroup.isOpen_mono hp (torusPositive_properties T hT).1
  obtain ⟨hi, hvol⟩ := (hv K hc).2 hp
  unfold CompactLieMeasureStatement
  intro h
  have hh : 0 < h := mul_pos (by exact_mod_cast hi) hmass
  have hchar (dt : pointMeasure T) (hdt : ReductionHaar e hT dt) :
      (h⁻¹ • dt).IsHaarMeasure ∧
      ∀ m : D.Measures, m.Standard ↔ LieSumData.InducedByTorus f (h⁻¹ • dt) m := by
    have := hdt.1
    have hh' := IsHaarMeasure.nnreal_smul dt (inv_ne_zero hh.ne')
    have hl : (h⁻¹ • dt) (K : Set (rationalPoints T.toGrp)) = 1 := by
      have he : dt (K : Set (rationalPoints T.toGrp)) = ↑h := by
        simpa only [h, ENNReal.coe_mul, ENNReal.coe_natCast] using hvol dt hdt
      rw [Measure.smul_apply, he, ENNReal.smul_def, smul_eq_mul, ← ENNReal.coe_mul,
        inv_mul_cancel₀ hh.ne', ENNReal.coe_one]
    refine ⟨hh', fun m => forall_congr' fun c => ?_⟩
    exact compact_normalization_iff (f c) K hc ho (fun J hj => (hv J hj).1)
      (h⁻¹ • dt) hl (m.dt c)
  have htorus := torusLieMeasure D e hT f
  refine ⟨hh, ?_, ?_⟩
  · obtain ⟨dt, hdt, _⟩ := hex
    obtain ⟨hu, hiff⟩ := hchar dt hdt
    obtain ⟨m, hm, hm'⟩ := htorus.1 (h⁻¹ • dt) hu
    exact ⟨m, (hiff m).mpr hm, fun n hn => hm' n ((hiff n).mp hn)⟩
  intro dt hdt
  have hiff := (hchar dt hdt).2
  refine ⟨hiff, ?_⟩
  intro m n hm hn
  obtain ⟨hs, hq⟩ := htorus.2.2 h hh (h⁻¹ • dt) m n ((hiff m).mp hm) (by
    rwa [smul_inv_smul₀ hh.ne'])
  refine ⟨hs, hq, ?_, D.value_scale m n hh hs⟩
  intro a ha c
  rw [D.facetTerm_eq m ha]
  unfold LieSumData.unitTerm weightedLieIntegral arthurIntegral
  rw [hq c, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul,
    NNReal.coe_inv, Complex.ofReal_inv]
  exact mul_left_comm _ _ _

namespace LieSumData

/-- When the two compact subgroups have equal reduction mass, a facet comparison
with mass-one compact measures gives a comparison with reduction measures.
The initial common class factors cancel before changing measures. -/
theorem FacetComparison.to_reduction
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    {D : LieSumData F} [T2Space D.G] [D.dg.Regular] [D.dg.IsMulRightInvariant]
    {E : LieSumData L} [T2Space E.G] [E.dg.Regular] [E.dg.IsMulRightInvariant]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    {U : CommGroupScheme (Spec (CommRingCat.of L))} [IsAffine U.X.left]
    {X : Type*} [AddCommGroup X] {Y : Type*} [AddCommGroup Y]
    {e : X ≃ₗ[ℤ] geometricCharacters T} {d : Y ≃ₗ[ℤ] geometricCharacters U}
    {hT : IsTorus T.toGrp} {hU : IsTorus U.toGrp}
    {dt : pointMeasure T} {du : pointMeasure U}
    {m m' : D.Measures} {n n' : E.Measures}
    {f : D.TorusIdentifications T} {g : E.TorusIdentifications U}
    {φ : D.C ≃ E.C} {q count dim : ℕ} {r : D.C → ℝ≥0}
    (h : D.FacetComparison m E n φ q count dim r)
    (hdt : ReductionHaar e hT dt) (hdu : ReductionHaar d hU du)
    (hm : m.Standard) (hn : n.Standard)
    (hm' : InducedByTorus f dt m') (hn' : InducedByTorus g du n')
    (heq : ((torusPositive T hT).relIndex (Plancherel.rationalCommonNormKernel T.toGrp) : ℝ≥0) *
        reductionMass e =
      ((torusPositive U hU).relIndex (Plancherel.rationalCommonNormKernel U.toGrp) : ℝ≥0) *
        reductionMass d) :
    D.FacetComparison m' E n' φ q count dim (fun _ => 1) := by
  refine ⟨h.1, h.2.1, fun c => ⟨one_pos, ?_⟩⟩
  have ha := hyperspecialMass_pos h.1 h.2.1 dim
  have h1 := (((compactLieMeasure D e hT f).2.2 dt hdt).2 m m' hm hm').2.2.1 _ ha c
  have h2 := (((compactLieMeasure E d hU g).2.2 du hdu).2 n n' hn hn').2.2.1 _ ha (φ c)
  rw [D.facetTerm_eq m' ha, E.facetTerm_eq n' ha, ← h1, ← h2,
    D.facetTerm_eq m ha, E.facetTerm_eq n ha, h.unitTerm_eq c, heq]

end LieSumData

/-- At a node the facet term for compact normalization is the same as
the unit term with reduction measures. -/
theorem TorusLieTower.standard_facetTerm {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    {X : Type*} [AddCommGroup X] (D : TorusLieTower T)
    {e : X ≃ₗ[ℤ] geometricCharacters T} {hT : IsTorus T.toGrp}
    {dt : pointMeasure T} (hdt : ReductionHaar e hT dt) (i : D.Index)
    {m n : (D.data i).Measures} (hm : m.Standard)
    (hn : LieSumData.InducedByTorus (D.ident i) dt n)
    {a : ℝ≥0} (ha : 0 < a) (c : (D.data i).C) :
    let h := ((torusPositive T hT).relIndex (Plancherel.rationalCommonNormKernel T.toGrp) : ℝ≥0) *
      reductionMass e
    (D.data i).facetTerm m a h c = (D.data i).unitTerm n c := by
  let := D.hausdorff i
  let := D.regular i
  let := D.right i
  have hc := compactLieMeasure (D.data i) e hT (D.ident i)
  exact ((hc.2.2 dt hdt).2 m n hm hn).2.2.1 a ha c

/-- The change of centralizer convention scales the entire stable recursion
by the reciprocal of a single compact volume. -/
theorem TorusLieTower.standard_scale {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    {X : Type*} [AddCommGroup X] (D : TorusLieTower T)
    (e : X ≃ₗ[ℤ] geometricCharacters T) (hT : IsTorus T.toGrp)
    {dt : pointMeasure T} (hdt : ReductionHaar e hT dt)
    {m : ∀ i, (D.data i).Measures} (hm : ∀ i, (m i).Standard)
    {z : D.Index → ℂ} (hz : D.Evaluates dt z) (i : D.Index) :
    let h := ((torusPositive T hT).relIndex (Plancherel.rationalCommonNormKernel T.toGrp) : ℝ≥0) *
      reductionMass e
    z i = (h : ℂ)⁻¹ * LieSumData.stableValue D.tower D.data m i := by
  intro h
  obtain ⟨n, hn, he⟩ := hz
  have hs (j : D.Index) : 0 < h ∧ ∀ c, (n j).dt c = h • (m j).dt c := by
    let := D.hausdorff j
    let := D.regular j
    let := D.right j
    have hc := compactLieMeasure (D.data j) e hT (D.ident j)
    exact ⟨hc.1, ((hc.2.2 dt hdt).2 _ _ (hm j) (hn j)).1⟩
  rw [he i]
  exact (stableMeasure (F := F) h (hs i).1).2 D.tower D.data m n (fun j => (hs j).2) i

private theorem compact_index_scale_iff (a b : ℕ) (w : ℝ≥0)
    (ha : 0 < (a : ℝ≥0) * w) (hb : 0 < (b : ℝ≥0) * w) (x y C : ℂ) :
    (((a : ℝ≥0) * w : ℝ≥0) : ℂ)⁻¹ * x = C * ((((b : ℝ≥0) * w : ℝ≥0) : ℂ)⁻¹ * y) ↔
    x = C * ((a : ℂ) / b) * y := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul ha.ne'
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hb.ne'
  have hw : (w : ℂ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul ha.ne'
  push_cast
  field_simp

open Langlands.Endoscopy.Nonstandard
open scoped ValuativeRel

/-- For paired centralizer measures the identity with coefficient `C` becomes an
identity for the two independent mass-one conventions with `C` multiplied by the
first compact index divided by the second. No nonvanishing of the values is needed. -/
theorem TorusLieTower.paired_standard_iff {A B : BasedDatum} (ψ : Isogeny A B)
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left] [IsAffine U.X.left]
    (e : A.X ≃ₗ[ℤ] geometricCharacters T) (d : B.X ≃ₗ[ℤ] geometricCharacters U)
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (D : TorusLieTower T) (E : TorusLieTower U)
    (hp : GoodPrime ψ (ringChar 𝓀[F])) (hc : CompatibleTori ψ e d)
    {m : ∀ i, (D.data i).Measures} {n : ∀ j, (E.data j).Measures}
    (hm : ∀ i, (m i).Standard) (hn : ∀ j, (n j).Standard)
    {dt : pointMeasure T} {du : pointMeasure U} (h : PairedHaar ψ e d dt du)
    {z : D.Index → ℂ} {y : E.Index → ℂ} (hz : D.Evaluates dt z) (hy : E.Evaluates du y)
    (i : D.Index) (j : E.Index) (C : ℂ) :
    let a := (torusPositive T hT).relIndex (Plancherel.rationalCommonNormKernel T.toGrp)
    let b := (torusPositive U hU).relIndex (Plancherel.rationalCommonNormKernel U.toGrp)
    z i = C * y j ↔ LieSumData.stableValue D.tower D.data m i =
      C * ((a : ℂ) / b) * LieSumData.stableValue E.tower E.data n j := by
  intro a b
  obtain ⟨_, _, dt₀, du₀, z₀, y₀, ht, hu, _, hz₀, hy₀, hs⟩ :=
    pairedStableNormalization ψ e d hT hU D E hp hc
  obtain ⟨_, _, _, _, _, _, he⟩ := hs dt du z y h hz hy
  have hmass := (pairedReductionHaar ψ e d hT hU hp hc).2.1
  have ha : 0 < (a : ℝ≥0) * reductionMass e := by
    let := D.hausdorff i
    let := D.regular i
    let := D.right i
    exact (compactLieMeasure (D.data i) e hT (D.ident i)).1
  have hb : 0 < (b : ℝ≥0) * reductionMass d := by
    let := E.hausdorff j
    let := E.regular j
    let := E.right j
    exact (compactLieMeasure (E.data j) d hU (E.ident j)).1
  rw [he i j C, D.standard_scale e hT ht hm hz₀ i, E.standard_scale d hU hu hn hy₀ j,
    hmass]
  exact compact_index_scale_iff a b _ (hmass ▸ ha) hb _ _ _

end Langlands.Endoscopy.Weighted
