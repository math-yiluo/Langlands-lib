import Langlands.Endoscopy.LieTrace.ConeGrade
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Local density by descending adjoint rank -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.Cone
open Filter Set MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Hecke.TestFunction
open LieAlgebra Module LieKernel.CartanSaturation ConicGerm NormedSpace
open scoped _root_.Topology NNReal

section Slice
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
  [ProperSpace F] {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y] [IsUltrametricDist Y]
  [FiniteDimensional F Y] [MeasurableSpace Y] [BorelSpace Y] [TotallyDisconnectedSpace Y]

private lemma slice (μ : Measure Y) [μ.IsAddHaarMeasure] (ρ : Measure Y) [SigmaFinite ρ]
    (hρ : ρ = μ ∨ ρ = 0) (D E : Distribution Y) (c : ℂ) (hE : ∀ y, DensityAt ρ E y)
    (z : Y) (P W : Submodule F Y) (hPW : IsCompl P W) (j : P →L[F] Y)
    (L : Y →L[F] Y →L[F] Y) (hj : ∀ p : P, L (j p) z = p.val) (Q : (Y → Y) → Prop)
    (hQ : ∀ᶠ x in 𝓝 (0 : Y), ∃ k : Y → Y, (∀ y, HasSum
      (fun n : ℕ => (n.factorial : F)⁻¹ • ((L x ^ n) y)) (k y)) ∧ (ScalesOn D univ k 1 ∧ Q k))
    (A : Y ≃L[F] Y) (G : Y →L[F] Y) (hAG : ∀ x y, A (L x y) = L (G x) (A y))
    (H : W ≃ₗ[F] W) (hlift : ∀ w : W, A (z + w.val) = z + (H w).val)
    (v : Basis (Fin (finrank F W)) F W) (d : Fin (finrank F W) → F) (hd : ∀ i, ‖d i‖ < 1)
    (hv : ∀ i, H (v i) = d i • v i)
    (a b : ℝ≥0) (ha : a ≠ 0) (hb : b ≠ 0) (s B : ℂ)
    (hs : ((a : ℝ) : ℂ) * B = ((b : ℝ) : ℂ) * s) (hB : ‖B * c‖ < 1)
    (hA : μ.map A.symm = a • μ)
    (hH : ∀ ν : Measure (P × W), ν.IsAddHaarMeasure →
      ν.map ((LinearEquiv.refl F P).prodCongr H).symm = b • ν)
    (hD : ∀ f : SchwartzBruhat Y, D (pullback A.toHomeomorph.symm f) = s * (E f + c * D f))
    (hl : ∀ᶠ w in 𝓝 (0 : W), w ≠ 0 → ∀ k, Q k → DensityAt ρ D (k (z + w.val))) :
    DensityAt ρ D z := by
  have := FiniteDimensional.proper F Y
  have := FiniteDimensional.proper F P
  have := FiniteDimensional.proper F W
  obtain ⟨φ, h0, he, ν, hν, hφ⟩ := transverse μ L z P W hPW j hj
  let T := H.toContinuousLinearEquiv.toHomeomorph
  have ht : T 0 = 0 := H.map_zero
  suffices DensityAt ρ D (φ 0) by rwa [h0] at this
  refine box μ ρ hρ D E c hE A.toHomeomorph T φ ν hφ a b ha hb s B hs hB hA (hH _ hν) hD
    (fun _ hn => diagonal v H d hd hv hn) ?_ ht
  have hx : Tendsto (fun p : P × W => (p.1, T p.2)) (𝓝 0) (𝓝 0) := by
    have h := (continuous_fst.prodMk (T.continuous.comp continuous_snd)).tendsto (0 : P × W)
    simpa [ht, Function.comp_def] using! h
  have hj' : Tendsto (fun p : P × W => j p.1) (𝓝 0) (𝓝 0) := by
    simpa using! (j.continuous.comp continuous_fst).tendsto (0 : P × W)
  have hr := exp_pair L (fun k => ScalesOn D univ k 1 ∧ Q k) hQ A.toContinuousLinearMap G hAG
  filter_upwards [he, hx.eventually he, hj'.eventually hr,
    (continuous_snd.tendsto (0 : P × W)).eventually hl] with p hp ht' hk hw
  obtain ⟨hi, ⟨hi', hi''⟩, hiG, ⟨hiG', _⟩, hcov⟩ := hk
  rw [hp, ht']
  refine ⟨⟨z + (H p.2).val, _, _, hiG, hi, hiG', hi', ?_, rfl⟩,
    fun h => hw h _ hi''⟩
  exact (hcov (z + p.2.val)).trans (congrArg ⇑(exp (L (G (j p.1)))) (hlift p.2))

end Slice

section Lie
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Y : Type} [LieRing Y] [LieAlgebra F Y]
  [FiniteDimensional F Y] [TopologicalSpace Y] [IsModuleTopology F Y] [IsTopologicalAddGroup Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsKilling F Y] [TotallyDisconnectedSpace Y]

set_option maxHeartbeats 1600000 in
private lemma point (μ : Measure Y) [μ.IsAddHaarMeasure] (ρ : Measure Y) [SigmaFinite ρ]
    (hρ : ρ = μ ∨ ρ = 0) (hd : 0 < finrank F Y) (t : Fˣ)
    (ht : Tendsto (fun n : ℕ => (t : F)^n) atTop (𝓝 0)) (c : ℂ)
    (hc : ‖c‖ ≤ ‖Tempered.dilationRadius t‖ ^ finrank F Y) (D E : Distribution Y)
    (hD : InnerActions F (ScalesOn D univ)) (hE : ∀ y, DensityAt ρ E y)
    (heq : ∀ f : SchwartzBruhat Y, D (scalarDilation (t ^ 2) f) = E f + c * D f)
    {z : Y} (hz : z ∈ tripleCone Y)
    (ih : ∀ y, (y ∈ tripleCone Y → finrank F (ad F Y z).range < finrank F (ad F Y y).range) →
      DensityAt ρ D y) : DensityAt ρ D z := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have := IsModuleTopology.toContinuousSMul F Y
  let d := (Module.finBasis F Y).equivFun
  let e : Y ≃ₜ (Fin (finrank F Y) → F) :=
    { d.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap d.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap d.symm.toLinearMap }
  let n := NormedAddCommGroup.induced Y _ d d.injective
  let M := n.toMetricSpace.replaceTopology e.isEmbedding.eq_induced
  let nY : NormedAddCommGroup Y := { n with toMetricSpace := M, dist_eq := n.dist_eq }
  let : NormedSpace F Y := ⟨fun c y => by
    change ‖d (c • y)‖ ≤ ‖c‖ * ‖d y‖
    rw [map_smul, norm_smul]⟩
  let : IsUltrametricDist Y := ⟨fun x y z => by
    change ‖d x - d z‖ ≤ max ‖d x - d y‖ ‖d y - d z‖
    simpa only [dist_eq_norm] using dist_triangle_max (d x) (d y) (d z)⟩
  have := FiniteDimensional.proper F Y
  obtain ⟨W, v, m, g, u, hu, hg, hPW, hs, hlift, hjump⟩ := grade D hD t hz
  let P := (ad F Y z).range
  have := FiniteDimensional.proper F P
  have := FiniteDimensional.proper F W
  let : LieRing (Module.End F Y) := LieRing.ofAssociativeRing
  let L : Y →L[F] Y →L[F] Y := (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (ad F Y).toLinearMap).toContinuousLinearMap
  let a := ad F Y z
  obtain ⟨s, hsec⟩ := a.rangeRestrict.exists_rightInverse_of_surjective a.range_rangeRestrict
  let j : P →L[F] Y := (-s).toContinuousLinearMap
  have hj (p : P) : L (j p) z = p.val := by
    change ⁅-s p, z⁆ = p.val
    rw [neg_lie, lie_skew]
    exact congrArg Subtype.val (LinearMap.congr_fun hsec p)
  let A := (ambient t g).toContinuousLinearEquiv
  let G := g.toLinearEquiv.toLinearMap.toContinuousLinearMap
  let H := dilationEquiv v m t.ne_zero
  let Q := fun k : Y → Y => ∃ i : Y ≃ₗ⁅F⁆ Y, k = i
  obtain ⟨B, hB, hlt⟩ := factors t ht (rank_lt hd z) hc hu
  have hq := (distribHaarChar_pos (A := F) (g := t)).ne'
  refine slice μ ρ hρ D E c hE z P W hPW j L hj Q ?_ A G ?_ H hlift v
    (fun i => (t : F) ^ (2 + m i)) ?_ (dilate_basis v m _) _ _ (pow_ne_zero _ hq)
    (pow_ne_zero _ hq) u⁻¹ B hB hlt (ambient_map μ t g) (fun ν _ => transverse_map hPW v m hs t ν)
    ?_ ?_
  · filter_upwards [hD.1] with x hx
    obtain ⟨k, hk, hk'⟩ := hx
    refine ⟨k, fun y => ?_, hk', k, rfl⟩
    have hp (r : ℕ) : (L x ^ r) y = (ad F Y x ^ r) y := by
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, ih]
        rfl
    simp only [hp]
    exact hk y
  · intro x y
    change ambient t g ⁅x,y⁆ = ⁅g x,ambient t g y⁆
    rw [ambient_apply, ambient_apply, LieEquiv.map_lie, lie_smul]
  · intro i
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp ht)
      (by omega)
  · intro f
    rw [← heq]
    have he : D (scalarDilation (t ^ 2) f) = u * D (pullback A.toHomeomorph.symm f) := by
      apply hg _ _ (subset_univ _) (subset_univ _)
      intro y
      rw [scalarDilation_apply, pullback_apply]
      apply congrArg f
      apply A.toHomeomorph.injective
      rw [Homeomorph.apply_symm_apply]
      change ambient t g _ = g y
      rw [ambient_apply]
      change ((↑t : F) ^ 2) • g ((↑((t ^ 2)⁻¹) : F) • y) = g y
      rw [map_smul, smul_smul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
        mul_inv_cancel₀ (pow_ne_zero _ t.ne_zero), one_smul]
    rw [he, inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (hu ▸ one_ne_zero))]
  · filter_upwards [hjump] with w hw hn k hk
    obtain ⟨i, rfl⟩ := hk
    apply ih
    intro hmem
    rw [rank_ad_map]
    apply hw hn
    simpa using map_cone i.symm hmem

/-- Decrease the codimension of the adjoint image whenever the slice leaves its origin. -/
lemma all_points (μ : Measure Y) [μ.IsAddHaarMeasure] (ρ : Measure Y) [SigmaFinite ρ]
    (hρ : ρ = μ ∨ ρ = 0) (hd : 0 < finrank F Y) (t : Fˣ)
    (ht : Tendsto (fun n : ℕ => (t : F)^n) atTop (𝓝 0)) (c : ℂ)
    (hc : ‖c‖ ≤ ‖Tempered.dilationRadius t‖ ^ finrank F Y) (D E : Distribution Y)
    (hD : InnerActions F (ScalesOn D univ)) (hE : ∀ y, DensityAt ρ E y)
    (heq : ∀ f : SchwartzBruhat Y, D (scalarDilation (t ^ 2) f) = E f + c * D f)
    (hout : ∀ y ∉ tripleCone Y, DensityAt ρ D y) (z : Y) : DensityAt ρ D z := by
  induction z using (_root_.measure (fun x : Y => finrank F Y - finrank F (ad F Y x).range)).wf.induction with
  | h z ih =>
    by_cases hz : z ∈ tripleCone Y
    · refine point μ ρ hρ hd t ht c hc D E hD hE heq hz ?_
      intro y hy
      by_cases hm : y ∈ tripleCone Y
      · apply ih y
        change finrank F Y - finrank F (ad F Y y).range < finrank F Y - finrank F (ad F Y z).range
        have := (ad F Y y).range.finrank_le
        have := hy hm
        omega
      exact hout y hm
    exact hout z hz

end Lie
end Langlands.Endoscopy.LieTrace.Cone
