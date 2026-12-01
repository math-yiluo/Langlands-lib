import Langlands.BaseChange.EllipticHeckeOrbitalLocalConstancyStatement
import Langlands.BaseChange.EllipticHeckeCells
import Langlands.Group.GL.CentralQuotientMeasure
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.TestFunctions
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UniformSpace.Compact

/-! # Uniform local constancy of elliptic orbital integrals of Hecke functions -/

noncomputable section

open Filter Matrix MeasureTheory Set Topology
open scoped Pointwise Uniformity

namespace Langlands.BaseChange

open JacquetLanglands

universe u

namespace EllipticHecke

open EllipticRankOne

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ}

local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
local notation "ι" => Fin (m + 1)
local notation "G" => GeneralLinear (m + 1) F
local notation "V" => ι → F
local notation "Z" => Subgroup.center G
local notation "Q" => G ⧸ Z
local notation "S" => Sphere F m
local notation "π" => (QuotientGroup.mk' Z)

private def qConj (x : G) (q : Q) : G := q.out * x * q.out⁻¹

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp] private theorem qConj_mk (x g : G) : qConj x (π g) = g * x * g⁻¹ := by
  obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul Z g
  change (QuotientGroup.mk g : Q).out * x * (QuotientGroup.mk g : Q).out⁻¹ = _
  rw [hz, _root_.mul_inv_rev, mul_assoc g (z : G) x, (Subgroup.mem_center_iff.mp z.2 x).symm]
  simp only [mul_assoc, mul_inv_cancel_left]

private theorem continuous_qConj (x : G) : Continuous (qConj x) := by
  apply (QuotientGroup.isQuotientMap_mk Z).continuous_iff.mpr
  have he : qConj x ∘ (QuotientGroup.mk : G → Q) = fun g => g * x * g⁻¹ :=
    funext (qConj_mk x)
  rw [he]
  exact (continuous_id.mul (continuous_const (y := x))).mul continuous_inv

private theorem exists_compact_conjugators (A B : Elliptic F m) {f : G → ℂ}
    (hf : HasCompactSupport f) :
    ∃ C : Set G, IsCompact C ∧ ∀ g y : G, y ∈ ({A.val, B.val} : Set G) →
      f (g * y * g⁻¹) ≠ 0 → ∃ z ∈ Z, g * z ∈ C := by
  let a := LocalField.residueNormalizedAbsoluteValue F
  let bounds (k : ι × ι) (g : G) := max (a (g.val k.1 k.2)) (a ((g⁻¹).val k.1 k.2))
  have ha : Continuous a := Plancherel.continuous_residueNormalizedAbsoluteValue F
  have hbound (k : ι × ι) : Continuous (bounds k) :=
    (ha.comp (Units.continuous_val.matrix_elem k.1 k.2)).max
      (ha.comp ((Units.continuous_val.comp continuous_inv).matrix_elem k.1 k.2))
  have hc : IsCompact (⋃ k : ι × ι, bounds k '' tsupport f) :=
    isCompact_iUnion fun k => hf.isCompact.image (hbound k)
  obtain ⟨R, hR⟩ := hc.bddAbove
  have hE : ∀ g ∈ ({A.val, B.val} : Set G), Irreducible g.val.charpoly := by
    intro g hg
    rcases (mem_insert_iff.mp hg) with h | h
    · exact h ▸ A.property
    · exact (mem_singleton_iff.mp h) ▸ B.property
  obtain ⟨C, hC, hC'⟩ := exists_isCompact_conj_entry_le (Nat.succ_pos m)
    (IsCompact.insert isCompact_singleton _) hE R
  refine ⟨C, hC, fun g y hy hfy => hC' g y hy fun i j => ?_⟩
  have h := hR (mem_iUnion.mpr ⟨(i, j), mem_image_of_mem (bounds (i, j))
    (subset_tsupport f hfy)⟩)
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

private theorem exists_uniform_agreement [CompactSpace S] {C : Set G} (hC : IsCompact C)
    {φ : G × S → ℂ} (hφ : IsLocallyConstant φ) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ g ∈ C, ∀ v w : S, dist v w < δ → φ (g, v) = φ (g, w) := by
  let E : Set (G × (S × S)) := {p | φ (p.1, p.2.1) = φ (p.1, p.2.2)}
  have h₁ : Continuous (fun p : G × (S × S) => (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have h₂ : Continuous (fun p : G × (S × S) => (p.1, p.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hE : IsOpen E := ((hφ.comp_continuous h₁).prodMk (hφ.comp_continuous h₂)) (diagonal ℂ)
  have hprod : C ×ˢ diagonal S ⊆ E := by
    rintro ⟨g, v, w⟩ ⟨_, h⟩
    change v = w at h
    simp [E, h]
  obtain ⟨U, W, _, hW, hCU, hSW, hUW⟩ := generalized_tube_lemma hC isCompact_diagonal hE hprod
  have hWU : W ∈ 𝓤 S := by
    rw [← nhdsSet_diagonal_eq_uniformity]
    exact hW.mem_nhdsSet.mpr hSW
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_uniformity_dist.mp hWU
  refine ⟨min ε 1, lt_min hε zero_lt_one, min_le_right _ _, fun g hg v w hvw => ?_⟩
  exact hUW (show (g, v, w) ∈ U ×ˢ W from
    ⟨hCU hg, hεW (hvw.trans_le (min_le_left _ _))⟩)

private theorem integral_eq_of_corrections [MeasurableSpace Q] [BorelSpace Q]
    (μ : Measure Q) [μ.IsHaarMeasure] [Measure.IsMulRightInvariant μ] [T2Space Q]
    (A B : Elliptic F m) (K H : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (hH : IsCompact (H : Set G)) (hInt : ∀ h ∈ H, IntegralEntries h)
    (hcor : ∀ v : S, correction A B v.nonzero ∈ H)
    (hsmall : ∀ (v : S) (g : G) (j : ι) (a : Fˣ), LeadingColumn g j →
      inverseColumn g j = (a : F) • v.val →
      g * (correction A B v.nonzero * B.val * (correction A B v.nonzero)⁻¹ * A.val⁻¹) * g⁻¹ ∈ K)
    (f : G → ℂ) (hf : HarishChandraSchwartz.IsBiInvariant K.toSubgroup f) (hfc : HasCompactSupport f) :
    ∫ q, f (qConj B.val q) ∂μ = ∫ q, f (qConj A.val q) ∂μ := by
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_unitSphere
  have hfLoc : IsLocallyConstant f :=
    HarishChandraSchwartz.IsBiInvariant.isLocallyConstant (K := ⟨K, hK⟩) hf
  obtain ⟨C₀, hC₀, hC₀'⟩ := exists_compact_conjugators A B hfc
  let h (v : S) := correction A B v.nonzero
  let φ (p : G × S) := f ((p.1 * h p.2) * B.val * (p.1 * h p.2)⁻¹)
  have φ_eq (g : G) (v : S) : φ (g, v) = f (qConj B.val (π g * π (h v))) := by
    rw [← map_mul, qConj_mk]
  have hh : Continuous h := by
    change Continuous ((fun p : Elliptic F m × {v : V // v ≠ 0} => correction A p.1 p.2) ∘
      (fun v : S => (B, v.nonzero)))
    exact (continuous_correction A).comp (continuous_const.prodMk continuous_sphere_nonzero)
  have hprod : Continuous (fun p : G × S => p.1 * h p.2) :=
    continuous_fst.mul (hh.comp continuous_snd)
  have hconj : Continuous (fun p : G × S => (p.1 * h p.2) * B.val * (p.1 * h p.2)⁻¹) :=
    (hprod.mul (continuous_const (y := B.val))).mul hprod.inv
  have hφ : IsLocallyConstant φ := hfLoc.comp_continuous hconj
  let C := C₀ * (H : Set G)
  obtain ⟨δ, hδ, hδ₁, hagree⟩ := exists_uniform_agreement (hC₀.mul hH) hφ
  have hagree' (g : G) (v w : S) (hvw : dist v w < δ) : φ (g, v) = φ (g, w) := by
    by_cases hg : π g ∈ π '' C
    · obtain ⟨g', hg', he⟩ := hg
      have heq (u : S) : φ (g', u) = φ (g, u) := by rw [φ_eq, φ_eq, he]
      rw [← heq v, ← heq w]
      exact hagree g' hg' v w hvw
    · have hzero (u : S) : φ (g, u) = 0 := by
        by_contra hu
        obtain ⟨z, hz, hzC⟩ := hC₀' (g * h u) B.val (by simp) hu
        have hzπ : π z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
        apply hg
        refine ⟨(g * h u * z) * (h u)⁻¹, mul_mem_mul hzC (H.inv_mem (hcor u)), ?_⟩
        simp only [map_mul, map_inv, hzπ, mul_one, one_mul, mul_assoc, mul_inv_cancel]
      rw [hzero v, hzero w]
  have hcompare (g : G) (j : ι) (a : Fˣ) (v : S) (hj : LeadingColumn g j)
      (hv : inverseColumn g j = (a : F) • v.val) : φ (g, v) = f (qConj A.val (π g)) := by
    let k := g * (h v * B.val * (h v)⁻¹ * A.val⁻¹) * g⁻¹
    have hk : k ∈ K := hsmall v g j a hj hv
    have he : (g * h v) * B.val * (g * h v)⁻¹ = k * (g * A.val * g⁻¹) := by
      dsimp only [k]
      group
    change f ((g * h v) * B.val * (g * h v)⁻¹) = _
    rw [he, qConj_mk]
    simpa only [mul_one] using hf k hk 1 K.one_mem (g * A.val * g⁻¹)
  have hIntegrable (y : G) (hy : y ∈ ({A.val, B.val} : Set G)) :
      Integrable (fun q => f (qConj y q)) μ := by
    apply (hfLoc.continuous.comp (continuous_qConj y)).integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact
      (hC₀.image (QuotientGroup.continuous_mk (N := Z))) (fun q hq => ?_)
    have he : π (Quotient.out q) = q := QuotientGroup.out_eq' q
    obtain ⟨z, hz, hzC⟩ := hC₀' (Quotient.out q) y hy hq
    have hzπ : π z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
    refine ⟨_, hzC, ?_⟩
    change π (Quotient.out q * z) = q
    rw [map_mul, hzπ, mul_one, he]
  obtain ⟨t, hcell, hdisj, hcover⟩ := exists_cell_cover (F := F) (m := m) hδ hδ₁
  have hmeas (s : Set Q) (hs : s ∈ t) : MeasurableSet s := by
    obtain ⟨j, w, rfl⟩ := hcell s hs
    exact (isOpen_cell δ j w).measurableSet
  have hsum (y : G) (hy : y ∈ ({A.val, B.val} : Set G)) :
      ∫ q, f (qConj y q) ∂μ = ∑ s ∈ t, ∫ q in s, f (qConj y q) ∂μ := by
    have he := integral_biUnion_finset (μ := μ) (f := fun q => f (qConj y q)) t
      hmeas hdisj (fun _ _ => (hIntegrable y hy).integrableOn)
    simpa only [hcover, Measure.restrict_univ] using he
  rw [hsum B.val (by simp), hsum A.val (by simp)]
  apply Finset.sum_congr rfl
  intro s hs
  have hsMeas := hmeas s hs
  obtain ⟨j, w, rfl⟩ := hcell s hs
  have hpre := preimage_mul_cell δ j w (hInt _ (hcor w)) (hInt _ (H.inv_mem (hcor w)))
    (correction_mulVec A B w.nonzero)
  have hmp := measurePreserving_mul_right μ (π (h w))
  symm
  calc
    ∫ q in cell δ j w, f (qConj A.val q) ∂μ =
        ∫ q in cell δ j w, f (qConj B.val (q * π (h w))) ∂μ := by
      apply setIntegral_congr_fun hsMeas
      intro q
      refine Quotient.inductionOn q fun g hg => ?_
      change π g ∈ cell δ j w at hg
      obtain ⟨hj, a, v, hv, hvw⟩ := (mk_mem_cell_iff hδ₁).mp hg
      exact (hcompare g j a v hj hv).symm.trans ((hagree' g v w hvw).trans (φ_eq g w))
    _ = ∫ q in cell δ j w, f (qConj B.val q) ∂μ := by
      have he := hmp.setIntegral_preimage_emb (Homeomorph.mulRight (π (h w))).measurableEmbedding
        (fun q => f (qConj B.val q)) (cell δ j w)
      rw [hpre] at he
      exact he

private theorem localConstancy [CharZero F] [MeasurableSpace Q] [BorelSpace Q]
    (μ : Measure Q) [μ.IsHaarMeasure] (γ : G) (hγ : IsRegularElliptic γ)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    ∃ U : Set G, IsOpen U ∧ γ ∈ U ∧
      ∀ f : G → ℂ, HarishChandraSchwartz.IsBiInvariant K.toSubgroup f → HasCompactSupport f →
        ∀ x ∈ U, ∫ q, f (qConj x q) ∂μ = ∫ q, f (qConj γ q) ∂μ := by
  have := LocalFieldTopology.generalLinear_t2Space F (m + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  have := LocalFieldTopology.generalLinear_secondCountableTopology F (m + 1)
  have : IsClosed (Z : Set G) := by
    simpa only [Set.centralizer_univ, Subgroup.coe_center] using
      (Set.isClosed_centralizer (Set.univ : Set G))
  have : Measure.IsMulRightInvariant μ := GeneralLinear.haar_centralQuotient_isMulRightInvariant μ
  let A : Elliptic F m := ⟨γ, hγ.2⟩
  obtain ⟨H, U, hH, hInt, hU, hAU, hcorr⟩ := exists_uniform_correction A K
  have hopen : IsOpen {x : G | Irreducible x.val.charpoly} := by
    convert isOpen_regularElliptic F (m + 1) using 1
    ext x
    exact ⟨fun hx => ⟨PerfectField.separable_of_irreducible hx, hx⟩, fun hx => hx.2⟩
  refine ⟨Subtype.val '' U, hopen.isOpenMap_subtype_val _ hU, ⟨A, hAU, rfl⟩, ?_⟩
  rintro f hf hfc x ⟨B, hB, rfl⟩
  exact integral_eq_of_corrections μ A B K H hK hH hInt (fun v => (hcorr B hB v).1)
    (fun v => (hcorr B hB v).2) f hf hfc

end EllipticHecke

/-- The compactly supported functions bi-invariant under a fixed compact open subgroup have
constant orbital integrals on one neighborhood of a regular elliptic element. -/
theorem ellipticHeckeOrbitalLocalConstancy : EllipticHeckeOrbitalLocalConstancyStatement.{u} := by
  intro F _ _ _ _ _ n hn
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ m =>
    dsimp only
    intro μ _ γ hγ K hK
    let := centralQuotientMeasurableSpace F (m + 1)
    have := centralQuotientBorelSpace F (m + 1)
    exact EllipticHecke.localConstancy (m := m) μ γ hγ K hK

end Langlands.BaseChange
