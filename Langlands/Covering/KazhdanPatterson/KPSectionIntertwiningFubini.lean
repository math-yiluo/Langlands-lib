import Langlands.Covering.KazhdanPatterson.KPSectionAverageBasics
import Langlands.Covering.KazhdanPatterson.KPSectionIntertwiningMajorant

/-! # Fubini for the Eisenstein section average and the intertwining integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global NumberField
open Langlands.Global.PrimitiveAdelicHeight
open _root_.MeasureTheory

universe u v

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E}
  {H S : Subgroup E} {hB : H ≤ borelPreimage p} {χ : H →* ℂˣ}
  {f : E → ℂ}

local notation "Q" => H ⧸ S.subgroupOf H

/-- The integrand of the section average is jointly continuous in the torus coset and
section argument. -/
theorem continuous_kpSectionAverageIntegrand_prod
    (hH : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a)
    (hf : ∀ h : H, (h : E) ∈ S → ∀ e, f (h * e) = kpSectionFactor p H hB χ h * f e)
    (hfc : Continuous f) (hfactor : Continuous (kpSectionFactor p H hB χ)) :
    Continuous (fun x : Q × E => kpSectionAverageIntegrand p H S hB χ f x.2 x.1) := by
  let q : H → Q := QuotientGroup.mk
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  apply (hq.prodMap (IsOpenQuotientMap.id (X := E))).continuous_comp_iff.mp
  change Continuous (fun x : H × E => kpSectionAverageIntegrand p H S hB χ f x.2 (x.1 : Q))
  simp_rw [kpSectionAverageIntegrand_mk hH hf]
  exact ((hfactor.inv₀ (kpSectionFactor_ne_zero p H hB χ)).comp continuous_fst).mul
    (hfc.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_snd))

variable (U : UnipotentLiftFamily p s) (w : Equiv.Perm (Fin r))

local notation "Y" => permutationInversions r w⁻¹ → Adeles K
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K

/-- The integrand on the product of the averaging quotient and the Weyl coordinates. -/
def kpSectionIntertwiningIntegrand (hB : H ≤ borelPreimage p) (χ : H →* ℂˣ)
    (f : E → ℂ) (g : E) (x : Q × Y) : ℂ :=
  borelIntertwiningIntegrand U w (fun e => kpSectionAverageIntegrand p H S hB χ f e x.1) g x.2

private local instance : MeasurableSpace Q := borel Q
private local instance : BorelSpace Q := ⟨rfl⟩

/-- The joint integrand for section averaging and Weyl intertwining is absolutely
integrable under the positive spherical bound in the dominant chamber. -/
theorem integrable_kpSectionIntertwiningIntegrand
    [CompactSpace (AdeleQuotient K)] [CompactSpace Q]
    (hp : Continuous p)
    (hH : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a)
    (hf : ∀ h : H, (h : E) ∈ S → ∀ e, f (h * e) = kpSectionFactor p H hB χ h * f e)
    (hfc : Continuous f) (hfactor : Continuous (kpSectionFactor p H hB χ))
    (L : upperUnipotent r (Adeles K) →* E) (hL : IsCompatibleBorelLift U L)
    (hLc : Continuous L) (hpL : ∀ y, p (L y) = y.val)
    (l : Fin r → ℝ) (hl : IsKPEisensteinDominant l) {M : ℝ}
    (hM : ∀ e, ‖f e‖ ≤ M * iwasawaWeight K r (fun i => l i + borelRho r i) (p e))
    (μ : Measure Q) [IsFiniteMeasure μ]
    (ν : Measure (Adeles K)) (hν : IsCovolumeOneAdeleHaar ν) (g : E) :
    Integrable (kpSectionIntertwiningIntegrand U w (S := S) hB χ f g)
      (μ.prod (Measure.pi fun _ => ν)) := by
  have : ν.IsAddHaarMeasure := hν.1
  let orbit (y : Y) := (s (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
    borelUnipotentLift U (weylInversionMatrix w y) * g
  have hOrbit : Continuous orbit := by
    dsimp only [orbit]
    simp_rw [borelUnipotentLift_eq_compatible U L hL]
    refine (continuous_const.mul (hLc.comp ?_)).mul continuous_const
    refine (unitriangularEntryHomeomorph (R := Adeles K)).symm.continuous.comp (continuous_pi fun ij => ?_)
    simp only [weylInversionMatrix, Matrix.of_apply]
    split_ifs with h
    · exact continuous_apply (⟨ij.val, h⟩ : permutationInversions r w⁻¹)
    · exact continuous_const
  have hjoint : Continuous (fun x : Q × E => kpSectionAverageIntegrand p H S hB χ f x.2 x.1) :=
    continuous_kpSectionAverageIntegrand_prod hH hf hfc hfactor
  have hcomp : Continuous (fun x : Q × Y => (x.1, orbit x.2)) :=
    continuous_fst.prodMk (hOrbit.comp continuous_snd)
  have hF : Continuous (kpSectionIntertwiningIntegrand U w (S := S) hB χ f g) := by
    change Continuous ((fun x : Q × E => kpSectionAverageIntegrand p H S hB χ f x.2 x.1) ∘
      fun x : Q × Y => (x.1, orbit x.2))
    exact hjoint.comp hcomp
  let a (i : Fin r) := l i + borelRho r i
  let W := iwasawaWeight K r a
  let B (h : H) := ‖(kpSectionFactor p H hB χ h)⁻¹‖ * M * W (p h)
  have hBcont : Continuous B :=
    (((hfactor.inv₀ (kpSectionFactor_ne_zero p H hB χ)).norm.mul continuous_const).mul
      ((continuous_iwasawaWeight K r a).comp (hp.comp continuous_subtype_val)))
  let q : H → Q := QuotientGroup.mk
  let V (t : ℝ) : Set Q := q '' (B ⁻¹' Set.Iio t)
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  obtain ⟨C, hC⟩ := isCompact_univ.elim_directed_cover V
    (fun t => hq.isOpenMap _ (isOpen_Iio.preimage hBcont))
    (by
      intro x _
      obtain ⟨h, rfl⟩ := hq.surjective x
      refine Set.mem_iUnion.mpr ⟨B h + 1, h, ?_, rfl⟩
      change B h < B h + 1
      exact lt_add_one _)
    (fun t₁ t₂ => ⟨max t₁ t₂,
      Set.image_mono (Set.preimage_mono (Set.Iio_subset_Iio (le_max_left _ _))),
      Set.image_mono (Set.preimage_mono (Set.Iio_subset_Iio (le_max_right _ _)))⟩)
  have hW : Integrable (fun y : Y => W (p (orbit y))) (Measure.pi fun _ => ν) := by
    have hint := (integrable_borelIntertwiningIntegrand_kpEisensteinSphericalWeight_comp
      U L hL hpL l hl ν hν w g).norm
    simpa only [borelIntertwiningIntegrand, Function.comp_apply, kpEisensteinSphericalWeight,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (iwasawaWeight_pos K r _ _).le] using hint
  refine ((hW.const_mul C).comp_snd μ).mono' hF.aestronglyMeasurable (ae_of_all _ ?_)
  intro x
  obtain ⟨h, hh, hx⟩ := hC (Set.mem_univ x.1)
  change B h < C at hh
  change ‖kpSectionAverageIntegrand p H S hB χ f (orbit x.2) x.1‖ ≤ C * W (p (orbit x.2))
  rw [← hx, kpSectionAverageIntegrand_mk hH hf, norm_mul]
  let b : upperTriangularSubgroup r (Adeles K) :=
    ⟨p h, (BlockShape.singletons_mem_parabolic_iff _ _).mp (hB h.2)⟩
  have hmul (z : AdelicGL K r) : W (p h * z) = W (p h) * W z := by
    change W (b.val * z) = W b.val * W z
    dsimp only [W]
    rw [iwasawaWeight_mul_left K r a b z]
    simpa only [Subgroup.coe_one, mul_one] using
      congrArg (· * W z) (iwasawaWeight_borel_mul_compact K r a b 1).symm
  calc ‖(kpSectionFactor p H hB χ h)⁻¹‖ * ‖f (h * orbit x.2)‖
      ≤ ‖(kpSectionFactor p H hB χ h)⁻¹‖ * (M * W (p (h * orbit x.2))) :=
        mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    _ = B h * W (p (orbit x.2)) := by rw [map_mul, hmul, ← mul_assoc, ← mul_assoc]
    _ ≤ C * W (p (orbit x.2)) :=
      mul_le_mul_of_nonneg_right hh.le (iwasawaWeight_pos K r _ _).le

omit [IsTopologicalGroup E] in
/-- Fubini exchanges the torus average and the coordinate integral, with the torus
representative still appearing inside the Weyl intertwining integral. -/
theorem borelIntertwiningIntegral_kpSectionAverage_eq_integral
    (μ : Measure Q) [IsFiniteMeasure μ]
    (ν : Measure (Adeles K)) [SigmaFinite ν] (g : E)
    (hint : Integrable (kpSectionIntertwiningIntegrand U w (S := S) hB χ f g)
      (μ.prod (Measure.pi fun _ => ν))) :
    borelIntertwiningIntegral U ν w (kpSectionAverage p H S hB χ μ f) g =
      ∫ q : Q, borelIntertwiningIntegral U ν w
        (fun e => kpSectionAverageIntegrand p H S hB χ f e q) g ∂μ := by
  exact (integral_integral_swap (μ := μ) (ν := Measure.pi fun _ => ν)
    (f := fun q : Q => borelIntertwiningIntegrand U w
      (fun e => kpSectionAverageIntegrand p H S hB χ f e q) g) hint).symm

end Langlands.KazhdanPatterson
