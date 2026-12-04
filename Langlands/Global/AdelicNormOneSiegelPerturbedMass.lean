import Langlands.Global.AdelicNormOneSiegelRayTail
import Langlands.Global.AdelicHaarUnimodularityProof

/-! # Local quotient mass under commuting perturbations of a Siegel torus point -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Topology
open scoped CategoryTheory.MonObj ENNReal NNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global.AdelicSiegelFactors

open Langlands.GroupScheme AdelicGroupPoints PositiveRealTorus

section Haar

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H]

/-- Enlarging a right factor from a compact set with interior to its `(n+1)`-st power
costs at most the `n`-th power of a fixed finite covering number. -/
private theorem exists_measure_mul_pow_le (vol : Measure H) [vol.IsMulRightInvariant]
    {W : Set H} (hW : IsCompact W) (hWi : (interior W).Nonempty) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (L : Set H) (n : ℕ),
      vol (L * W ^ (n + 1)) ≤ (c : ℝ≥0∞) ^ n * vol (L * W) := by
  classical
  have hi : (interior (W⁻¹ : Set H)).Nonempty := by
    apply hWi.inv.mono
    exact interior_maximal
      (fun _ h => Set.mem_inv.mpr (interior_subset (Set.mem_inv.mp h))) isOpen_interior.inv
  obtain ⟨s, hs⟩ := compact_covered_by_mul_left_translates (hW.mul hW).inv hi
  have hcov (L : Set H) :
      L * (W * W) ⊆ ⋃ a ∈ s, (fun z => z * a⁻¹) ⁻¹' (L * W) := by
    rintro _ ⟨l, hl, w, hw, rfl⟩
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hs (Set.inv_mem_inv.mpr hw))
    obtain ⟨has, haw⟩ := mem_iUnion.mp ha
    have hw' : w * a⁻¹ ∈ W := by
      change a * w⁻¹ ∈ W⁻¹ at haw
      simpa only [Set.mem_inv, mul_inv_rev, inv_inv] using haw
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨has, by
      change (l * w) * a⁻¹ ∈ L * W
      rw [mul_assoc]
      exact Set.mul_mem_mul hl hw'⟩⟩
  let c := s.card + 1
  have hc : (s.card : ℝ≥0∞) ≤ (c : ℝ≥0∞) := by exact_mod_cast Nat.le_succ s.card
  have hstep (L : Set H) : vol (L * (W * W)) ≤ (c : ℝ≥0∞) * vol (L * W) := by
    refine (measure_mono (hcov L)).trans ((measure_biUnion_finset_le s _).trans ?_)
    simp only [measure_preimage_mul_right, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_left hc _
  refine ⟨c, Nat.succ_pos _, fun L n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        vol (L * W ^ (n + 1 + 1)) = vol ((L * W ^ n) * (W * W)) := by
          rw [pow_succ, pow_succ]
          simp only [mul_assoc]
        _ ≤ (c : ℝ≥0∞) * vol ((L * W ^ n) * W) := hstep _
        _ = (c : ℝ≥0∞) * vol (L * W ^ (n + 1)) := by rw [pow_succ, mul_assoc]
        _ ≤ (c : ℝ≥0∞) * ((c : ℝ≥0∞) ^ n * vol (L * W)) := mul_le_mul_right ih _
        _ = (c : ℝ≥0∞) ^ (n + 1) * vol (L * W) := by rw [pow_succ', mul_assoc]

end Haar

variable {F : Type} [Field F] [NumberField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ H}
    {ν : cocharacterLattice T}
    {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {j : T₀ ⟶ T}

local notation "A" => AdelicGroupPoints F H
local notation "A₁" => normOneSubgroup F H
local notation "Γ₁" => rationalNormOneSubgroup F H
local notation "Q₁" => NormOneRationalQuotient F H
local notation "μ₁" => normOneRationalQuotientHaarMeasure F H
local notation "aH" => positiveMap F H T i T₀ j
local notation "δ" => siegelModulusNN (i := i) (ν := ν) (j := j)

set_option maxHeartbeats 1600000 in
/-- A compact left factor and a factor `x` commuting with the chamber point are allowed
in the translating point. If `x` and `x⁻¹` belong to `V^N`, the cost in the folding
multiplicity is at most a fixed constant to the power `N+N` times the Siegel modulus. -/
theorem exists_lintegral_perturbed_torus_mul_le_siegelModulus (hH : IsConnectedReductive H)
    (hsetup : IsSiegelAlgebraicSetup F H T i ν T₀ j)
    (t : ℝ≥0ˣ) {D V : Set A} (hD : IsCompact D) (hV : IsCompact V)
    {E : Set A₁} (hE : IsCompact E) :
    ∃ (B : ℝ≥0∞) (c : ℕ), B ≠ ⊤ ∧ 1 ≤ c ∧
      ∀ a ∈ weakSimpleRootChamber F T₀ T j H i ν t,
      ∀ n : A₁, n.val ∈ D → ∀ x : A₁, Commute x.val (aH a) →
      ∀ N : ℕ, x.val ∈ V ^ N → x.val⁻¹ ∈ V ^ N →
      ∀ (f : A₁ → ℝ≥0∞), Measurable f → (∀ q ∈ Γ₁, ∀ w, f (q * w) = f w) →
        (∫⁻ e in E, f ((n * (hsetup.positiveNormOneMap F H T i ν T₀ j a * x)) * e)
            ∂(Measure.haar : Measure A₁)) ≤
          (B * (c : ℝ≥0∞) ^ (N + N) * (δ a : ℝ≥0∞)) *
            ∫⁻ q : Q₁, f q.out ∂μ₁ := by
  classical
  let vol : Measure A := Measure.haar
  let : vol.IsMulRightInvariant := adelicHaarUnimodularity.2 F H hH
  let Γ := rationalSubgroup F H
  have hd : DiscreteTopology Γ :=
    SetLike.isDiscrete_iff_discreteTopology.mp (isDiscrete_rationalSubgroup F H)
  obtain ⟨O, hOo, hO⟩ := isOpen_induced_iff.mp (isOpen_discrete ({1} : Set Γ))
  have hO1 : (1 : A) ∈ O := by
    change (1 : Γ) ∈ Subtype.val ⁻¹' O
    rw [hO]
    rfl
  obtain ⟨V₁, hV₁o, hV₁1, hV₁⟩ := exists_open_nhds_one_mul_subset (hOo.mem_nhds hO1)
  have hV₂1 : (1 : A) ∈ V₁ ∩ V₁⁻¹ := ⟨hV₁1, by simpa using hV₁1⟩
  obtain ⟨Wp, hWpc, hWp1, hWpV⟩ := exists_compact_subset (hV₁o.inter hV₁o.inv) hV₂1
  have hsep : ∀ r ∈ Γ, r ∈ Wp * Wp⁻¹ → r = 1 := by
    intro r hr hrW
    have hrO : r ∈ O := by
      obtain ⟨y, hy, z, hz, rfl⟩ := hrW
      exact hV₁ (Set.mul_mem_mul (hWpV hy).1
        (by simpa only [Set.mem_inv, inv_inv] using (hWpV (Set.mem_inv.mp hz)).2))
    change (⟨r, hr⟩ : Γ) ∈ Subtype.val ⁻¹' O at hrO
    rw [hO] at hrO
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp hrO)
  have hWp0 : vol Wp ≠ 0 :=
    (Measure.measure_pos_of_mem_nhds vol (mem_interior_iff_mem_nhds.mp hWp1)).ne'
  let W := (D⁻¹ * Wp ∪ V) ∪ Wp
  have hW : IsCompact W := ((hD.inv.mul hWpc).union hV).union hWpc
  have hWV : V ⊆ W := subset_union_right.trans subset_union_left
  have hWD : D⁻¹ * Wp ⊆ W := subset_union_left.trans subset_union_left
  obtain ⟨c, hc, hpow⟩ := exists_measure_mul_pow_le vol hW
    ⟨1, interior_mono (show Wp ⊆ W from subset_union_right) hWp1⟩
  let E' : Set A := Subtype.val '' (E * E⁻¹)
  have hE' : IsCompact E' := (hE.mul hE.inv).image continuous_subtype_val
  obtain ⟨B₀, hB₀, hch⟩ := exists_measure_conj_mul_le hH hsetup t hE' hW
  refine ⟨B₀ / vol Wp, c, ENNReal.div_ne_top hB₀ hWp0, hc,
    fun a ha n hn x hcomm N hx hxi f hf hinv => ?_⟩
  let z : A₁ := n * (hsetup.positiveNormOneMap F H T i ν T₀ j a * x)
  let L : Set A := (fun e => aH a * e * (aH a)⁻¹) '' E'
  let Z : Set A := (fun e => z.val * e * z.val⁻¹) '' E'
  let C := (B₀ / vol Wp) * (c : ℝ≥0∞) ^ (N + N) * (δ a : ℝ≥0∞)
  have hz : z.val = n.val * (x.val * aH a) := by
    simp only [z, Subgroup.coe_mul, IsSiegelAlgebraicSetup.positiveNormOneMap_val, hcomm.eq]
  let e : A ≃ᵐ A := (MeasurableEquiv.mulLeft x.val).trans (MeasurableEquiv.mulRight x.val⁻¹)
  have he : MeasurePreserving e vol vol :=
    (measurePreserving_mul_right vol x.val⁻¹).comp (measurePreserving_mul_left vol x.val)
  have hsub : Z * Wp ⊆ n.val • (e '' (L * W ^ (N + N + 1))) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, w, hw, rfl⟩
    have hnw : n.val⁻¹ * w ∈ W := hWD (Set.mul_mem_mul (Set.inv_mem_inv.mpr hn) hw)
    have htmp : x.val⁻¹ * (n.val⁻¹ * w) * x.val ∈ W ^ (N + N + 1) := by
      rw [show N + N + 1 = N + 1 + N by omega, pow_add, pow_succ]
      exact Set.mul_mem_mul (Set.mul_mem_mul (Set.pow_subset_pow_left hWV hxi) hnw)
        (Set.pow_subset_pow_left hWV hx)
    refine ⟨e ((aH a * y * (aH a)⁻¹) * (x.val⁻¹ * (n.val⁻¹ * w) * x.val)),
      ⟨_, Set.mul_mem_mul ⟨y, hy, rfl⟩ htmp, rfl⟩, ?_⟩
    change n.val * (x.val * ((aH a * y * (aH a)⁻¹) * (x.val⁻¹ * (n.val⁻¹ * w) * x.val)) *
      x.val⁻¹) = z.val * y * z.val⁻¹ * w
    rw [hz]
    group
  have hvol : vol (Z * Wp) ≤ (c : ℝ≥0∞) ^ (N + N) * (B₀ * (δ a : ℝ≥0∞)) := calc
    _ ≤ vol (n.val • (e '' (L * W ^ (N + N + 1)))) := measure_mono hsub
    _ = vol (L * W ^ (N + N + 1)) := by
      rw [measure_smul, ← he.measure_preimage_equiv, e.injective.preimage_image]
    _ ≤ (c : ℝ≥0∞) ^ (N + N) * vol (L * W) := hpow L (N + N)
    _ ≤ _ := mul_le_mul_right (hch a ha) _
  have htop : (c : ℝ≥0∞) ^ (N + N) * (B₀ * (δ a : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top c))
      (ENNReal.mul_ne_top hB₀ ENNReal.coe_ne_top)
  obtain ⟨hfin, hcard⟩ := HaarPacking.finite_inter_and_ncard_mul_le vol Γ hWpc.isClosed.measurableSet
    hWp0 hsep Z (ne_top_of_le_ne_top htop hvol)
  have hcnt : (((Γ : Set A) ∩ Z).ncard : ℝ≥0∞) ≤ C := by
    calc
      _ ≤ ((c : ℝ≥0∞) ^ (N + N) * (B₀ * (δ a : ℝ≥0∞))) / vol Wp :=
        (ENNReal.le_div_iff_mul_le (Or.inl hWp0) (Or.inl hWpc.measure_lt_top.ne)).mpr
          (hcard.trans hvol)
      _ = C := by simp only [C, div_eq_mul_inv]; ac_rfl
  let E₁ := (fun w : A₁ => z * w) '' E
  let D₁ := (fun w : A₁ => z * w * z⁻¹) '' (E * E⁻¹)
  have hE₁ : IsCompact E₁ := hE.image (continuous_const.mul continuous_id)
  have hdif : ∀ y ∈ E₁, ∀ w ∈ E₁, y * w⁻¹ ∈ D₁ := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨w, hw, rfl⟩
    exact ⟨y * w⁻¹, Set.mul_mem_mul hy (Set.inv_mem_inv.mpr hw), by simp [mul_assoc]⟩
  have hcnt₁ : ((((Γ₁ : Set A₁) ∩ D₁).encard : ℕ∞) : ℝ≥0∞) ≤ C := by
    have hm : MapsTo (Subtype.val : A₁ → A) ((Γ₁ : Set A₁) ∩ D₁) ((Γ : Set A) ∩ Z) := by
      rintro y ⟨hy, w, hw, rfl⟩
      refine ⟨(rationalNormOneSubgroupInclusion F H ⟨_, hy⟩).property, ?_⟩
      exact ⟨w.val, ⟨w, hw, rfl⟩, rfl⟩
    refine (ENat.toENNReal_mono (encard_le_encard_of_injOn hm Subtype.val_injective.injOn)).trans ?_
    rwa [← Set.Finite.cast_ncard_eq hfin, ENat.toENNReal_coe]
  let hΓ₁ := isDiscrete_rationalNormOneSubgroup F H
  let : Countable Γ₁ := LeftCosetSpace.countable_of_isDiscrete Γ₁ hΓ₁
  let haar₁ : Measure A₁ := Measure.haar
  have hfold := LeftCosetSpace.leftCosetSupportMeasure Γ₁ haar₁
    (LeftCosetSpace.isFundamentalDomain Γ₁ hΓ₁ haar₁) hE₁.isClosed.measurableSet
    MeasurableSet.univ (Set.subset_univ _) hdif
  have hfold' : Measure.map (LeftCosetSpace.mk Γ₁) (haar₁.restrict E₁) ≤ C • μ₁ := by
    simp only [Measure.restrict_univ] at hfold
    refine hfold.trans (Measure.le_iff.mpr fun s _ => ?_)
    change (_ : ℝ≥0∞) * μ₁ s ≤ C * μ₁ s
    exact mul_le_mul_left hcnt₁ _
  let fQ : Q₁ → ℝ≥0∞ := fun q => f q.out
  have hfQ : Measurable fQ := LeftCosetSpace.measurable_out_of_invariant Γ₁ hf hinv
  calc
    _ = ∫⁻ e in E₁, f e ∂haar₁ :=
      (measurePreserving_mul_left haar₁ z).setLIntegral_comp_emb
        (MeasurableEquiv.mulLeft z).measurableEmbedding f E
    _ = ∫⁻ q, fQ q ∂(Measure.map (LeftCosetSpace.mk Γ₁) (haar₁.restrict E₁)) := by
      rw [lintegral_map hfQ (LeftCosetSpace.measurable_mk _)]
      simp only [fQ, LeftCosetSpace.out_mk_of_invariant Γ₁ f hinv]
    _ ≤ ∫⁻ q, fQ q ∂(C • μ₁) := lintegral_mono' hfold' le_rfl
    _ = _ := by rw [lintegral_smul_measure]; rfl

end Langlands.Global.AdelicSiegelFactors
