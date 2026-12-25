import Langlands.Stabilization.Conventions.LogStrip
import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.Global.LeftCosetSubgroupSlice
import Langlands.Global.AdelicSplitCentreUnitaryCharacter

/-! # Evaluating the strip by slices of a rational fundamental domain -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Stabilization.Conventions

open Global Global.AdelicGroupPoints Global.RestrictionSplitCentre Global.LeftCosetSpace
open GroupScheme Elliptic TwistedElliptic

namespace LogStrip

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "H" => AdelicGroupPoints F G
local notation "N" => normOneSubgroup F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "Λ" => rationalNormOneSubgroup F G

/-- A basis of all the rational characters leaves no torsion factor. -/
theorem characters (m : AdelicVolume F G) :
    Nat.card (characterTorsion G) = 1 ∧ IsCharacterBasis m.basis := by
  have hz (t : characterTorsion G) : t.val = 0 := by
    have h := (AddCommGroup.mem_torsion t.val).mp t.property
    apply m.basis.equivFun.injective
    rw [map_zero]
    obtain ⟨n, hn, he⟩ := h.exists_nsmul_eq_zero
    apply IsOfFinAddOrder.eq_zero'
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, by rw [← map_nsmul, he, map_zero]⟩
  have hsub : Subsingleton (characterTorsion G) :=
    ⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩
  refine ⟨Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨0⟩⟩, ?_⟩
  constructor
  · intro x y h
    simp only [hz, add_zero, ← m.basis.equivFun_symm_apply] at h
    exact Prod.ext (m.basis.equivFun.symm.injective h) (hsub.elim _ _)
  · intro χ
    refine ⟨(m.basis.equivFun χ, 0), ?_⟩
    simp only [hz, add_zero, ← m.basis.equivFun_symm_apply, LinearEquiv.symm_apply_apply]

/-- Every left translate of the norm-one group has the same measure inside
    an exact rational transversal, in the coordinates given by left translation. -/
theorem fibre (hG : IsConnectedReductive G) (m : AdelicVolume F G)
    {D : Set H} (hD : MeasurableSet D) (huniq : ∀ g : H, ∃! δr : Γ, δr.val * g ∈ D)
    (g : H) : m.normOne {h : N | g * h.val ∈ D} = m.quotient Set.univ := by
  let := m.affine
  let := m.finiteType
  let := m.haarOne
  obtain ⟨⟨z, y⟩, rfl⟩ := (intrinsicNormOneDecomposition F G hG).surjective g
  let c := positiveCentreEquiv F G hG z
  have hc := Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G c.property)
  have heq : {h : N | intrinsicNormOneDecomposition F G hG (z, y) * h.val ∈ D} =
      (fun h : N => y * h) ⁻¹' subgroupSlice N D c.val := by
    ext h
    change c.val * y.val * h.val ∈ D ↔ y.val * h.val * c.val ∈ D
    rw [mul_assoc, hc]
  have hΓ : (Γ).comap (N).subtype = Λ := by
    ext x
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q, Subtype.ext hq⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, congrArg Subtype.val hq⟩
  let E := fundamentalDomain Λ (isDiscrete_rationalNormOneSubgroup F G)
  have hE : IsFundamentalDomain ((Γ).comap (N).subtype) E m.normOne := by
    rw [hΓ]
    exact isFundamentalDomain Λ _ _
  let : Countable ((Γ).comap (N).subtype) := hΓ.symm ▸ inferInstanceAs (Countable Λ)
  rw [heq, measure_preimage_mul, measure_subgroupSlice Γ N (rationalSubgroup_le_normOneSubgroup F G)
    hD huniq m.normOne hE]
  exact (quotientMeasure_univ Λ m.normOne E).symm

theorem on_region (hG : IsConnectedReductive G) (m : AdelicVolume F G)
    {D : Set H} (hD : IsFundamentalDomain Γ D m.full)
    (E : Set (Fin m.rank → ℝ)) (hE : MeasurableSet E) :
    m.full (D ∩ ((fun g i => dualEval F G (m.basis i) (characterLog F G g)) ⁻¹' E)) =
      volume E * m.quotient Set.univ := by
  let := m.affine
  let := m.finiteType
  let := m.haar
  let := m.haarOne
  let C := fun (g : H) (i : Fin m.rank) => dualEval F G (m.basis i) (characterLog F G g)
  have hC : Measurable C := Measurable.of_eval fun i =>
    ((continuous_dualEval F G (m.basis i)).comp (continuous_characterLog F G)).measurable
  have hinv (δr : Γ) : (fun x : H => δr • x) ⁻¹' (C ⁻¹' E) = C ⁻¹' E := by
    have he (x : H) : C (δr.val * x) = C x := by
      unfold C
      rw [characterLog_mul, (characterLog_eq_zero_iff F G _).mpr
        (rationalSubgroup_le_normOneSubgroup F G δr.property), zero_add]
    ext x
    change C (δr.val * x) ∈ E ↔ C x ∈ E
    rw [he]
  let T := fundamentalDomain Γ (isDiscrete_rationalSubgroup F G)
  have hT : MeasurableSet T := measurableSet_fundamentalDomain Γ _
  have hu : ∀ g : H, ∃! δr : Γ, δr.val * g ∈ T := fundamentalDomain_unique Γ _
  let J := fun p : (Fin m.rank → ℝ) × N => m.lift p.1 * p.2.val
  have hJ : Measurable J := (m.continuous.measurable.comp measurable_fst).mul
    (measurable_subtype_coe.comp measurable_snd)
  have hj (v : Fin m.rank → ℝ) (h : N) : C (J (v, h)) = v := by
    funext i
    change dualEval F G (m.basis i) (characterLog F G (m.lift v * h.val)) = v i
    rw [characterLog_mul, (characterLog_eq_zero_iff F G _).mpr h.property, add_zero, m.coordinates]
  change m.full (D ∩ (C ⁻¹' E)) = _
  rw [Set.inter_comm, hD.measure_set_eq (isFundamentalDomain Γ (isDiscrete_rationalSubgroup F G)
    m.full) (hC hE) hinv, m.product, Measure.map_apply hJ ((hC hE).inter hT),
    Measure.prod_apply (hJ ((hC hE).inter hT))]
  calc
    _ = ∫⁻ v, E.indicator (fun _ => m.quotient Set.univ) v ∂volume := by
      apply lintegral_congr
      intro v
      by_cases hv : v ∈ E
      · rw [Set.indicator_of_mem hv]
        convert fibre hG m hT hu (m.lift v) using 2
        ext h
        change (C (J (v, h)) ∈ E ∧ J (v, h) ∈ T) ↔ m.lift v * h.val ∈ T
        rw [hj, and_iff_right hv]
      · rw [Set.indicator_of_notMem hv, ← show m.normOne ∅ = 0 from measure_empty]
        congr 1
        ext h
        change (C (J (v, h)) ∈ E ∧ J (v, h) ∈ T) ↔ False
        simp [hj, hv]
    _ = _ := by rw [lintegral_indicator hE, setLIntegral_const, mul_comm]

end LogStrip

open LogStrip in
theorem logStripComparison : LogStripStatement := by
  intro F _ _ G hG m
  let := m.affine
  let := m.finiteType
  obtain ⟨ht, hb⟩ := characters m
  have hbox (D : Set (AdelicGroupPoints F G))
      (hD : IsFundamentalDomain (rationalSubgroup F G) D m.full) :
      m.full (D ∩ logStrip m.basis) = m.quotient Set.univ := by
    let E := Set.univ.pi fun _ : Fin m.rank => Set.Ico (0 : ℝ) 1
    have hE : MeasurableSet E := MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico
    have he : logStrip m.basis =
        (fun g i => dualEval F G (m.basis i) (characterLog F G g)) ⁻¹' E := by
      ext g
      simp [logStrip, E]
    rw [he, on_region hG m hD E hE, show E = Set.univ.pi
      (fun _ : Fin m.rank => Set.Ico (0 : ℝ) 1) from rfl,
      Real.volume_pi_Ico (a := fun _ : Fin m.rank => 0) (b := fun _ => 1)]
    simp
  have hmass (t : ℝ) (ht' : IsCovolume m.full t) : m.covolume = t := by
    obtain ⟨D, hD⟩ := ht'.2.2.2.2.1
    have h := ht'.2.2.2.2.2 _ m.basis hb D hD
    rw [ht, Nat.cast_one, one_mul, hbox D hD] at h
    exact h
  refine ⟨ht, hb, fun D hD => ⟨on_region hG m hD, hbox D hD⟩, hmass, ?_⟩
  rintro ⟨hG', t, hcov, hord⟩
  have he := hmass t hcov
  subst t
  exact ⟨⟨(ENNReal.toReal_pos_iff.mp hcov.2.1).2⟩, hcov.2.1, hG', hord⟩

end Langlands.Stabilization.Conventions
