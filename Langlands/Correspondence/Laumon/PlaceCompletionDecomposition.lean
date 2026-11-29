import Langlands.Correspondence.Laumon.PlaceValuationLocalization
import Langlands.FieldTheory.DenseSeparableGeneration
import Langlands.Galois.Local.SpectralDefinitions
import Langlands.Galois.RestrictAlongTower
import Langlands.Galois.RestrictedRamification.ClosureChange

/-! # The decomposition group from dense restriction -/

open IntermediateField Langlands.FieldTheory Langlands.LocalGalois
open scoped NNReal Pointwise Topology

namespace Langlands.Henniart.Laumon

private theorem continuous_galois_of_intertwines
    {E Ω F L : Type*} [Field E] [Field Ω] [Algebra E Ω] [Field F] [Field L]
    [Algebra F L] [Algebra.IsIntegral F L]
    (i : Ω →+* L) (f : Gal(L/F) →* Gal(Ω/E))
    (h : ∀ σ x, i (f σ x) = σ (i x)) : Continuous f := by
  classical
  apply continuous_of_continuousAt_one f
  change Filter.Tendsto f (𝓝 1) (𝓝 (f 1))
  rw [map_one]
  apply Filter.tendsto_def.mpr
  intro U hU
  obtain ⟨T, hT, hTU⟩ := (krullTopology_mem_nhds_one_iff E Ω U).mp hU
  let := hT
  obtain ⟨s, hs⟩ := (essFiniteType_iff (K := T)).mp inferInstance
  let M := adjoin F (↑(s.image i) : Set L)
  have hM : FiniteDimensional F M :=
    finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  apply (krullTopology_mem_nhds_one_iff F L _).mpr
  refine ⟨M, hM, fun σ hσ ↦ hTU ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff, ← hs]
  apply (forall_mem_adjoin_smul_eq_self_iff E (f σ)).mpr
  intro x hx
  apply i.injective
  change i (f σ x) = i x
  rw [h]
  exact (IntermediateField.mem_fixingSubgroup_iff M σ).mp hσ (i x)
    (subset_adjoin F _ (Finset.mem_image_of_mem i hx))

section

variable {R K Ω F L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω] [IsSepClosure K Ω]
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [Algebra K F]
    [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L] [IsSepClosure F L]

variable (e : Ω ≃ₐ[K] separableClosure K L)

local notation "v" => spectralValuation F L
local notation "ι" =>
  AlgHom.comp (IntermediateField.val (separableClosure K L)) (AlgEquiv.toAlgHom e)
local notation "B" => integralClosure R Ω

omit [Algebra K F] [IsScalarTower K F L] in
private theorem stabilizer_preserves_integers (Q : Ideal B) [Q.IsPrime]
    (hv : ∀ b : B, v (ι b) ≤ 1 ∧ (b ∈ Q ↔ v (ι b) < 1))
    {r : R} (hr : r ≠ 0) (hvr : v (ι (algebraMap R Ω r)) < 1)
    {τ : Gal(Ω/K)} (hτ : τ ∈ MulAction.stabilizer Gal(Ω/K) Q)
    {x : Ω} (hx : v (ι x) ≤ 1) :
    v (ι (τ x)) ≤ 1 := by
  obtain ⟨a, b, hb, heq⟩ :=
    exists_mul_eq_of_valuation_le_one (K := K) ((v).comap (ι).toRingHom) Q hv hr hvr hx
  have hτb : τ • b ∉ Q := by
    intro h
    have h' : τ • b ∈ τ • Q := hτ.symm ▸ h
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul] at h'
    exact hb h'
  have hunit : v (ι (τ • b : B)) = 1 :=
    le_antisymm (hv _).1 (le_of_not_gt fun h ↦ hτb ((hv _).2.mpr h))
  have h := congrArg (v ∘ ι ∘ τ) heq
  change v (ι (τ (x * (b : Ω)))) = v (ι (τ • a : B)) at h
  rw [map_mul, map_mul, map_mul] at h
  change v (ι (τ x)) * v (ι (τ • b : B)) = _ at h
  rw [hunit, mul_one] at h
  exact h.le.trans (hv _).1

set_option maxHeartbeats 420000 in
private theorem stabilizer_fixes_preimage (hDense : DenseRange (algebraMap K F))
    (Q : Ideal B) [Q.IsPrime]
    (hv : ∀ b : B, v (ι b) ≤ 1 ∧ (b ∈ Q ↔ v (ι b) < 1))
    {r : R} (hr : r ≠ 0) (hvr : v (ι (algebraMap R Ω r)) < 1)
    {τ : Gal(Ω/K)} (hτ : τ ∈ MulAction.stabilizer Gal(Ω/K) Q)
    {x : Ω} (y : F) (hy : algebraMap F L y = ι x) :
    τ x = x := by
  let : NormedField L := spectralNorm.normedField F L
  let π : Ω := algebraMap R Ω r
  have hπ₀ : π ≠ 0 := by
    change algebraMap R Ω r ≠ 0
    rw [IsScalarTower.algebraMap_apply R K Ω]
    simpa only [map_zero] using
      (algebraMap K Ω).injective.ne ((IsFractionRing.injective R K).ne hr)
  have hπ : ι π ≠ 0 := by
    change (ι).toRingHom π ≠ 0
    exact (map_ne_zero (ι).toRingHom).mpr hπ₀
  have hsmall : ‖ι π‖ < 1 := NNReal.coe_lt_coe.mpr hvr
  have hfixπ : τ π = π := by
    change τ (algebraMap R Ω r) = algebraMap R Ω r
    rw [IsScalarTower.algebraMap_apply R K Ω, τ.commutes]
  apply (ι).injective
  by_contra hne
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hsmall
  have hrad : 0 < ‖ι (π ^ n)‖ := by
    rw [map_pow, norm_pow]
    exact pow_pos (norm_pos_iff.mpr hπ) n
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp hDense y _ hrad
  let w := algebraMap K Ω a
  have hw : ι w = algebraMap F L (algebraMap K F a) :=
    ((ι).commutes a).trans (IsScalarTower.algebraMap_apply K F L a)
  have happrox : ‖ι x - ι w‖ ≤ ‖ι (π ^ n)‖ := by
    rw [← hy, hw, ← map_sub]
    exact ((spectralNorm_extends (y - algebraMap K F a)).trans
      (dist_eq_norm y (algebraMap K F a)).symm).le.trans ha.le
  have hz : v (ι ((x - w) / π ^ n)) ≤ 1 := by
    change ‖ι ((x - w) / π ^ n)‖ ≤ 1
    rw [map_div₀, map_sub, norm_div, div_le_iff₀ hrad, one_mul]
    exact happrox
  have hz' := stabilizer_preserves_integers e Q hv hr hvr hτ hz
  have happrox' : ‖ι (τ x) - ι w‖ ≤ ‖ι (π ^ n)‖ := by
    change ‖ι (τ ((x - w) / π ^ n))‖ ≤ 1 at hz'
    rw [map_div₀, map_sub, show τ w = w from τ.commutes a, map_pow, hfixπ,
      map_div₀, map_sub, norm_div, div_le_iff₀ hrad, one_mul] at hz'
    exact hz'
  have htriangle : ‖ι (τ x) - ι x‖ ≤
      max ‖ι (τ x) - ι w‖ ‖ι x - ι w‖ := by
    rw [show ι (τ x) - ι x = (ι (τ x) - ι w) - (ι x - ι w) by abel]
    exact_mod_cast (v).map_sub (ι (τ x) - ι w) (ι x - ι w)
  have hbound := htriangle.trans (max_le happrox' happrox)
  rw [map_pow, norm_pow] at hbound
  exact (not_le_of_gt hn) hbound

set_option maxHeartbeats 550000 in
/-- For an embedding of separable closures centered at `Q`, restriction from the
complete field gives the Galois group of the decomposition field, with its Krull
topology. The embedding carries the decomposition field into the complete field. -/
theorem exists_place_completion_galois (hDense : DenseRange (algebraMap K F))
    (Q : Ideal B) [Q.IsPrime]
    (hv : ∀ b : B, v (ι b) ≤ 1 ∧ (b ∈ Q ↔ v (ι b) < 1))
    {r : R} (hr : r ≠ 0) (hvr : v (ι (algebraMap R Ω r)) < 1) :
    let E := fixedField (MulAction.stabilizer Gal(Ω/K) Q)
    ∃ (i₀ : E →+* F) (φ : Gal(L/F) ≃ₜ* Gal(Ω/E)),
      DenseRange i₀ ∧ (∀ a : E, ι a = algebraMap F L (i₀ a)) ∧
        ∀ σ x, ι (φ σ x) = σ (ι x) := by
  let D := MulAction.stabilizer Gal(Ω/K) Q
  let E := fixedField D
  let N := separableClosure K L
  have : IsSepClosed L := IsSepClosure.sep_closed F
  have : IsSepClosure K N := separableClosure.isSepClosure K L
  let ρ := e.symm.autCongr.toMonoidHom.comp ((AlgEquiv.restrictNormalHom N).comp
    (AlgEquiv.restrictScalarsHom K : Gal(L/F) →* Gal(L/K)))
  have hcomm (σ : Gal(L/F)) (x : Ω) : ι (ρ σ x) = σ (ι x) := by
    change (e (e.symm (((σ.restrictScalars K).restrictNormal N) (e x))) : L) = _
    rw [e.apply_symm_apply]
    exact (σ.restrictScalars K).restrictNormal_commutes N (e x)
  have hgen : adjoin F (N : Set L) = ⊤ :=
    (adjoin_separableClosure_of_denseRange hDense L).trans
      ((separableClosure.eq_top_iff F L).mpr inferInstance)
  have hρinj : Function.Injective ρ :=
    e.symm.autCongr.injective.comp (restrictNormalHom_injective_of_adjoin_eq_top N hgen)
  have hρcont : Continuous ρ :=
    (Langlands.Galois.continuous_autCongr e.symm).comp
      (continuous_restrictNormalHom_of_tower N)
  let H : ClosedSubgroup Gal(Ω/K) := ⟨ρ.range, (isCompact_range hρcont).isClosed⟩
  have hfixed (x : Ω) : x ∈ fixedField H.toSubgroup ↔ ι x ∈ Set.range (algebraMap F L) := by
    rw [mem_fixedField_iff, InfiniteGalois.mem_range_algebraMap_iff_fixed]
    constructor
    · intro hx σ
      rw [← hcomm, hx (ρ σ) ⟨σ, rfl⟩]
    · rintro hx _ ⟨σ, rfl⟩
      exact (ι).injective ((hcomm σ x).trans (hx σ))
  have hle : H.toSubgroup ≤ D := by
    rintro _ ⟨σ, rfl⟩
    change ρ σ • Q = Q
    ext b
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, (hv _).2, (hv b).2]
    change v (ι ((ρ σ)⁻¹ (b : Ω))) < 1 ↔ v (ι b) < 1
    rw [← map_inv, hcomm]
    exact Iff.of_eq (congrArg (· < 1) (NNReal.eq (spectralNorm_eq_of_equiv σ⁻¹ (ι b)).symm))
  have hge : D ≤ (fixedField H.toSubgroup).fixingSubgroup := by
    intro τ hτ
    apply (mem_fixingSubgroup_iff _ τ).mpr
    intro x hx
    obtain ⟨y, hy⟩ := (hfixed x).mp hx
    exact stabilizer_fixes_preimage e hDense Q hv hr hvr hτ y hy
  rw [InfiniteGalois.fixingSubgroup_fixedField H] at hge
  have hHD := le_antisymm hle hge
  have hDE : E.fixingSubgroup = H.toSubgroup := by
    change (fixedField D).fixingSubgroup = _
    rw [← hHD]
    exact InfiniteGalois.fixingSubgroup_fixedField H
  let f : Gal(L/F) →* Gal(Ω/E) :=
    E.fixingSubgroupEquiv.toMonoidHom.comp (ρ.codRestrict _ fun σ ↦ hDE ▸ ⟨σ, rfl⟩)
  have hf (σ : Gal(L/F)) (x : Ω) : ι (f σ x) = σ (ι x) := hcomm σ x
  have hfbij : Function.Bijective f := by
    refine ⟨fun σ τ h ↦ hρinj (congrArg (AlgEquiv.restrictScalarsHom K) h), ?_⟩
    intro τ
    have hτ : AlgEquiv.restrictScalarsHom K τ ∈ E.fixingSubgroup :=
      (E.fixingSubgroupEquiv.symm τ).property
    rw [hDE] at hτ
    obtain ⟨σ, hσ⟩ := hτ
    exact ⟨σ, AlgEquiv.restrictScalarsHom_injective K hσ⟩
  have hhomeo : IsHomeomorph f := isHomeomorph_iff_continuous_bijective.mpr
    ⟨continuous_galois_of_intertwines (ι).toRingHom f hf, hfbij⟩
  let φ := (MulEquiv.ofBijective f hfbij).toContinuousMulEquiv
    (fun _ ↦ hhomeo.homeomorph.isOpen_preimage)
  let iE : E →+* L := (ι).toRingHom.comp E.val.toRingHom
  let g := algebraMap F L
  have hrange : ∀ a : E, iE a ∈ g.fieldRange := by
    intro a
    exact (hfixed a).mp (hHD ▸ a.property)
  let i₀ : E →+* F := g.rangeRestrictFieldEquiv.symm.toRingHom.comp
    (iE.codRestrict g.fieldRange.toSubring hrange)
  have hi₀ (a : E) : g (i₀ a) = ι a := by
    exact g.rangeRestrictFieldEquiv_apply_symm_apply ⟨iE a, hrange a⟩
  refine ⟨i₀, φ, hDense.mono ?_, fun a ↦ (hi₀ a).symm, hf⟩
  rintro _ ⟨a, rfl⟩
  refine ⟨algebraMap K E a, g.injective ?_⟩
  rw [hi₀]
  exact ((ι).commutes a).trans (IsScalarTower.algebraMap_apply K F L a)

end

end Langlands.Henniart.Laumon
