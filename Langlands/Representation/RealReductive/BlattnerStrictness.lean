import Langlands.Representation.RealReductive.IntegralBlattnerConstructionReductionStatement
import Langlands.Representation.RealReductive.BlattnerJacquetBound
import Langlands.Representation.RealReductive.CompactCartanIntegralShift
import Langlands.Representation.RealReductive.CompactCartanLowestKTypeDominance
import Langlands.Representation.RealReductive.CompactCentreDiscreteSeriesParameters
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.IrreducibleGKFiniteGeneration

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open RealReductiveGroup Filter
universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private theorem exists_dominant_translation (h𝔱 : R.IsCompactCartan 𝔱)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hint : R.IsAnalyticallyIntegral 𝔱 lam)
    (T : 𝔱) (ht : (lam T).im ≤ 0) {α : 𝔱 →ₗ[ℝ] ℂ} (ha : R.IsRoot 𝔱 α)
    (hn : (α T).im < 0) (r : ℝ) :
    ∃ μ : 𝔱 →ₗ[ℝ] ℂ, R.IsDominant 𝔱 (R.positiveRootsOfForm 𝔱 lam) μ ∧
      R.IsAnalyticallyIntegral 𝔱 μ ∧ r + ((lam + μ) T).im < 0 := by
  obtain ⟨n, hn'⟩ := exists_nat_gt (r / -(α T).im)
  have hn'' := (div_lt_iff₀ (neg_pos.mpr hn)).mp hn'
  have hf : (R.positiveRootsOfForm 𝔱 lam).Finite :=
    (compactCartanCharacterData R 𝔱 h𝔱).2.2.1.subset fun _ h => h.1
  have hd : ∀ᶠ m : ℕ in atTop, ∀ β ∈ R.positiveRootsOfForm 𝔱 lam,
      0 ≤ R.rootPairing 𝔱 (m • lam + n • α) β := by
    apply (eventually_all_finite hf).mpr
    intro β hβ
    obtain ⟨k, hk⟩ := exists_nat_gt (-(n : ℝ) * R.rootPairing 𝔱 α β / R.rootPairing 𝔱 lam β)
    filter_upwards [eventually_ge_atTop k] with m hm
    have hl := (div_lt_iff₀ hβ.2).mp (hk.trans_le (Nat.cast_le.mpr hm))
    simp only [rootPairing, LinearMap.add_apply, LinearMap.smul_apply, Complex.add_im,
      Complex.smul_im] at hl ⊢
    simp only [nsmul_eq_mul]
    linarith
  obtain ⟨m, hm⟩ := hd.exists
  let I := R.analyticallyIntegralForms 𝔱
  refine ⟨m • lam + n • α, hm, I.add_mem (I.nsmul_mem hint m)
    (I.nsmul_mem (R.isAnalyticallyIntegral_of_isRoot h𝔱 ha) n), ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Complex.add_im, Complex.smul_im]
  simp only [nsmul_eq_mul]
  linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) m) ht]

theorem integralBlattnerConstruction_max
    (hs : CompactCartanFundamentalSeriesStatement.{u,v})
    (hb : UnitaryCoinvariantBoundStatement.{u,v,max u v})
    (hj : JacquetWeightTranslationStatement.{u,v,max u v,max u v}) :
    IntegralBlattnerConstructionStatement.{u,v,max u v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R hc 𝔱 h𝔱 lam hhc hr hρ
  have hI := R.isInnerType_of_connectedSpace
  have hΔ := (compactCartanCharacterData R 𝔱 h𝔱).2.2.2.1 lam hr
  have hsft := R.isAnalyticallyIntegral_sub_rho_positiveRootsOfForm h𝔱
    (compactCartanCharacterData R) (compactCartanRootNegation R) hr hhc
  have hint : R.IsAnalyticallyIntegral 𝔱 lam := by
    change lam ∈ R.analyticallyIntegralForms 𝔱
    simpa only [sub_add_cancel] using (R.analyticallyIntegralForms 𝔱).add_mem hsft hρ
  have hlo := R.isCompactCartanDominantIntegralWeight_lowestKTypeWeight hI h𝔱 hΔ
    (fun _ h => h.2.le) hsft (fun α _ hα => hr α hα.1)
  obtain ⟨X, hi, ha, hu, hspec, hχ, htr⟩ := hs 𝔸 G R hI 𝔱 h𝔱 lam hr hΔ hsft hlo
  refine ⟨X, hi, ha, hu, ?_, hspec, _,
    R.isInfinitesimalCharacterOfParameter_compactCartanCentralCharacter h𝔱 hΔ lam, hχ⟩
  intro P hP f hf hk η he H hH hne
  have hfg := X.isFinitelyGenerated_of_isIrreducible hi
  have hfd := GKModule.finiteDimensional_quotient_nilradicalPower_one P X
    (osborneFiniteGeneration 𝔸 G R hI P hP X ha hfg)
  obtain ⟨T, ⟨α, hα, hn⟩, hη, hw⟩ := hj 𝔸 G R hI 𝔱 h𝔱 lam hr hint hΔ X ha hfg hχ
    P hP hfd f hf hk η he H hH hne
  rw [hη, lt_add_iff_pos_right]
  by_contra! ht
  obtain ⟨μ, hd, hμ, hneg⟩ := exists_dominant_translation h𝔱 hint T ht hα hn (P.rho H)
  obtain ⟨F, hF, hFi, hline, hyi, hya, hyu⟩ := htr μ hd hμ
  obtain ⟨g, hg, hg0, c, hc', he'⟩ := hw μ hd hμ F hF hFi hline
  have h := GKModule.jacquet_re_nonneg_of_coinvariant_bound hb _ hyi hya hyu P hP H hH g hg hg0 c he'
  exact hneg.not_ge (hc' ▸ h)

end Langlands.RealReductive
