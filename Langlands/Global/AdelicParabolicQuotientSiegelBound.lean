import Langlands.Global.AdelicRelativeCorootIwasawaMeasure
import Langlands.Global.AdelicLeviSiegelDecay
import Langlands.Global.AdelicWeakConstantTermLeviSiegelBound
import Langlands.Global.AdelicConstantTermAverage
import Langlands.Global.AdelicSiegelArchimedeanCell
import Langlands.Global.AdelicIntertwiningConvergenceReduction
import Langlands.Global.AdelicInducedInnerProductIntegrable
import Langlands.Global.AdelicFiniteVolumeProof
import Langlands.Global.LeftCosetSemidirectFiniteVolume

/-! # Integrals over a rational parabolic quotient on a Siegel chart of the Levi

Let `P = M U` be a standard parabolic subgroup of a connected reductive group `G` over a number
field, given by a standard parabolic family, and let `K` be an Iwasawa compact subgroup. For a
measurable function `f ≥ 0` on `G(𝔸)` that is left invariant under `P(F)`, the integral of `f`
over `P(F) ∩ G(𝔸)¹ \ G(𝔸)¹` is bounded by a constant times
`∫_{A_P^G} Φ(b) δ_P(b)⁻¹ db`, as soon as `f` is bounded by `Φ(b)` times the integrable majorant of
a fixed Siegel chart of `M(F) \ M(𝔸)¹` at all points `n b m k` with `n` in a fixed compact subset
of `U(𝔸)`, `b ∈ A_P^G`, `m` in the chart and `k ∈ K`.

The proof integrates in the relative Iwasawa coordinates `G(𝔸)¹ = U(𝔸) A_P^G M(𝔸)¹ K`
(`relativeCorootIwasawaMeasure`). The integral over a fundamental domain of `U(F)` in `U(𝔸)` is
the constant term along `U`, which is left `P(F)`-invariant
(`ConstantTermAverage.lowerConstantTerm_mul_left`); the remaining integral over a fundamental
domain of `M(F)` in `M(𝔸)¹` is then the integral over `M(F) \ M(𝔸)¹`, which is bounded on a
fixed Siegel chart by `exists_normOneSiegelIntegralBound`. Sets of the shape
`ω 𝔖_M A_P K`, with `ω` compact in `U(𝔸)` and `𝔖_M` a Siegel set of `M(𝔸)¹`, are the sets of
representatives for `P(F) \ G(𝔸)` used in the proof of Lemma 5.1 of Arthur, *A trace formula for
reductive groups I*, Duke Math. J. 45 (1978), printed p. 936. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints AdelicGroupPoints.ParabolicIwasawaMeasure
  PositiveRealTorus AdelicSiegelFactors

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  {T₁ : CommGroupScheme (Spec (CommRingCat.of F))} (k : T₁ ⟶ fam.T)

local notation "Pts" => AdelicGroupPoints F G
local notation "M" => fam.M J
local notation "p" => fam.p J
local notation "l" => fam.l J
local notation "u" => fam.iU J
local notation "a" => fam.a J
set_option quotPrecheck false in
local notation "hM" => (fam.isCompatible J).levi.isConnectedReductive
set_option quotPrecheck false in
local notation "ha" => (fam.isCompatible J).splitComponent
local notation "hU" => fam.isUnipotentRadical J
local notation "rad" => SubgroupFunctor.range (u ≫ p)
local notation "N" => AdelicSubgroupPoints.adelicPoints F G rad
local notation "ΓN" => AdelicSubgroupPoints.rationalSubgroup F G rad
local notation "B" => relativePositiveSubgroup (l ≫ p) a
local notation "M₁" => normOneSubgroup F M
local notation "Γ" => parabolicRationalNormOneSubgroup p
local notation "dn" => AdelicSubgroupPoints.normalizedHaarMeasure F G rad
local notation "mG" => map F M G (l ≫ p)
local notation "pp" => positivePointMap F M (fam.A J) a
local notation "bM" => positiveMap F M fam.T (fam.torus J) T₁ k
local notation "σM" => siegelRootLogSize (fam.torus J) fam.ν k
local notation "chamberM" => weakSimpleRootChamber F T₁ fam.T k M (fam.torus J) fam.ν
local notation "fdN" => LeftCosetSpace.fundamentalDomain ΓN
  (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G rad)
local notation "fdM" => LeftCosetSpace.fundamentalDomain (rationalNormOneSubgroup F M)
  (isDiscrete_rationalNormOneSubgroup F M)

local instance : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
local instance : IsAffineHom (fam.M J).X.hom := (hM).isAffineHom
local instance : IsIso (subgroupMultiplication (fam.l J) (fam.iU J)) :=
  Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication
    (⟨⟨fam.T, fam.i, fam.ν, J.val, fam.f J⟩, fam.isCompatible J⟩ :
      ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J)) fam.connectedReductive
    (fam.isUnipotentRadical J)

omit [IsAffineHom G.X.hom] in
/-- Integrating over the chosen fundamental domain of `U(F)` in `U(𝔸)` gives the lower constant
term along `U` when Haar measure is scaled by the inverse mass of `U(F) \ U(𝔸)`. -/
theorem setLIntegral_normalizedHaar_eq_lowerConstantTerm (U : SubgroupFunctor G)
    [IsClosed (AdelicSubgroupPoints.adelicPoints F G U : Set Pts)]
    {f : Pts → ℝ≥0∞} (hf : Measurable f) (g : Pts)
    (hinv : ∀ q ∈ AdelicSubgroupPoints.rationalSubgroup F G U,
      ∀ x : AdelicSubgroupPoints.adelicPoints F G U,
        f (((q * x : AdelicSubgroupPoints.adelicPoints F G U) : Pts) * g) = f ((x : Pts) * g)) :
    ∫⁻ v in LeftCosetSpace.fundamentalDomain (AdelicSubgroupPoints.rationalSubgroup F G U)
        (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G U), f ((v : Pts) * g)
        ∂AdelicSubgroupPoints.normalizedHaarMeasure F G U =
      ConstantTermAverage.lowerConstantTerm F G U f g := by
  rw [ConstantTermAverage.lowerConstantTerm_eq F G U hf g hinv,
    AdelicSubgroupPoints.normalizedHaarMeasure, Measure.restrict_smul, lintegral_smul_measure,
    AdelicSubgroupPoints.quotientMassNormalizer, ← EisensteinConstantTerm.haar_fundamentalDomain_eq]
  rfl

local instance : IsClosedImmersion (u ≫ p).hom.hom.left := fam.closedU J
local instance radicalPointsClosed : IsClosed (N : Set Pts) :=
  AdelicSubgroupPoints.isClosed_adelicPoints_range F G (u ≫ p)
local instance : LocallyCompactSpace N := (radicalPointsClosed fam J).locallyCompactSpace
local instance : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G rad) :=
  fam.compactSpace_radicalRationalQuotient J

/-- The restriction of the normalized Haar measure of `U(𝔸)` to the fundamental domain of `U(F)`
is a probability measure. -/
theorem isProbabilityMeasure_restrict_fundamentalDomain :
    IsProbabilityMeasure ((dn).restrict fdN) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact AdelicSubgroupPoints.normalizedHaarMeasure_fundamentalDomain rad⟩

/-- The integral of `f(n y k)` over `k ∈ K`, for the Haar probability measure, and over `n` in
the chosen fundamental domain of `U(F)` in `U(𝔸)`, for the mass-one normalization of Haar measure
on `U(𝔸)`. -/
def radicalCompactIntegral (f : Pts → ℝ≥0∞) (y : Pts) : ℝ≥0∞ :=
  ∫⁻ κ, ∫⁻ n in fdN, f (n.val * y * κ.val) ∂dn ∂compactHaarProbability F G K hK.isCompact

theorem measurable_radicalCompactIntegral {f : Pts → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fam.radicalCompactIntegral J hK f) := by
  have := fam.isProbabilityMeasure_restrict_fundamentalDomain J
  have h0 : Measurable fun q : (Pts × K) × N => f (q.2.val * q.1.1 * q.1.2.val) :=
    hf.comp (((continuous_subtype_val.comp continuous_snd).mul
      (continuous_fst.comp continuous_fst)).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).measurable
  exact h0.lintegral_prod_right'.lintegral_prod_right'

/-- **Bound on the radical-compact integral.** Let `f` be left invariant under `P(F)` and let
`Ω_N ⊆ U(𝔸)` meet every coset `U(F) n`. If `f(n y k) ≤ c` for `n ∈ Ω_N` and `k ∈ K`, then the
radical-compact integral of `f` at `y` is at most `c`. -/
theorem radicalCompactIntegral_le {f : Pts → ℝ≥0∞}
    (hinv : ∀ g₀ ∈ rationalImage F p, ∀ x, f (g₀ * x) = f x) {ΩN : Set N}
    (hcov : ∀ n : N, ∃ r ∈ ΓN, r * n ∈ ΩN) {y : Pts} {c : ℝ≥0∞}
    (hc : ∀ n ∈ ΩN, ∀ κ ∈ K, f (n.val * y * κ) ≤ c) :
    fam.radicalCompactIntegral J hK f y ≤ c := by
  have := fam.isProbabilityMeasure_restrict_fundamentalDomain J
  have hpt : ∀ (κ : K) (n : N), f (n.val * y * κ.val) ≤ c := by
    intro κ n
    obtain ⟨r, hr, hrn⟩ := hcov n
    have hr' : (r : Pts) ∈ rationalImage F p :=
      rationalImage_comp_le u p ((mem_rationalSubgroup_range_iff (u ≫ p) r).mp hr)
    calc f (n.val * y * κ.val) = f (r.val * (n.val * y * κ.val)) := (hinv _ hr' _).symm
      _ = f ((r * n).val * y * κ.val) := by rw [Subgroup.coe_mul, mul_assoc, mul_assoc, mul_assoc]
      _ ≤ c := hc _ hrn _ κ.property
  calc fam.radicalCompactIntegral J hK f y
      ≤ ∫⁻ _κ, ∫⁻ _n, c ∂((dn).restrict fdN) ∂compactHaarProbability F G K hK.isCompact :=
        lintegral_mono fun κ => lintegral_mono fun n => hpt κ n
    _ = c := by simp

/-- **Levi invariance.** For `f` left invariant under `P(F)`, the radical-compact integral is left
invariant under `M(F)`: the inner integral over `U(F) \ U(𝔸)` is the constant term of `f` along
`U`, which is left invariant under `P(F)`. -/
theorem radicalCompactIntegral_rational_mul {f : Pts → ℝ≥0∞} (hf : Measurable f)
    (hinv : ∀ g₀ ∈ rationalImage F p, ∀ x, f (g₀ * x) = f x) {q : AdelicGroupPoints F M}
    (hq : q ∈ AdelicGroupPoints.rationalSubgroup F M) (y : Pts) :
    fam.radicalCompactIntegral J hK f (mG q * y) = fam.radicalCompactIntegral J hK f y := by
  have hqP : mG q ∈ rationalImage F p := by
    obtain ⟨r, rfl⟩ := hq
    exact rationalImage_comp_le l p ⟨r, rfl⟩
  have hinvN : ∀ g : Pts, ∀ r ∈ ΓN, ∀ x : N, f (((r * x : N) : Pts) * g) = f ((x : Pts) * g) := by
    intro g r hr x
    have hr' : (r : Pts) ∈ rationalImage F p :=
      rationalImage_comp_le u p ((mem_rationalSubgroup_range_iff (u ≫ p) r).mp hr)
    rw [Subgroup.coe_mul, mul_assoc]
    exact hinv _ hr' _
  have hΓ : (∀ w ∈ ΓN, ((w : N) : Pts) ∈ rationalImage F p) ∧
      ∀ l' ∈ rationalImage F p, ∀ w ∈ ΓN, ∃ w' ∈ ΓN, ((w' : N) : Pts) = l' * w * l'⁻¹ := by
    refine ⟨fun w hw => rationalImage_comp_le u p ((mem_rationalSubgroup_range_iff (u ≫ p) w).mp hw),
      fun l' hl' w hw => ?_⟩
    have h := conj_mem_rationalImage p u hU.1.isNormal hl'
      ((mem_rationalSubgroup_range_iff (u ≫ p) w).mp hw)
    refine ⟨⟨_, rationalImage_le_adelicPoints (u ≫ p) h⟩,
      (mem_rationalSubgroup_range_iff (u ≫ p) _).mpr h, rfl⟩
  have hnorm : ∀ l' ∈ rationalImage F p, ∀ w ∈ N, l' * w * l'⁻¹ ∈ N := by
    rintro _ ⟨x, rfl⟩ w hw
    exact conj_mem_adelicPoints_range p u hU.1.isNormal _ hw
  unfold radicalCompactIntegral
  refine lintegral_congr fun κ => ?_
  simp_rw [mul_assoc]
  rw [setLIntegral_normalizedHaar_eq_lowerConstantTerm rad hf _ (hinvN _),
    setLIntegral_normalizedHaar_eq_lowerConstantTerm rad hf _ (hinvN _)]
  exact ConstantTermAverage.lowerConstantTerm_mul_left F G rad (rationalImage F p) hΓ hnorm hf
    hinv ⟨mG q, hqP⟩ (y * κ.val)

/-- Elements of the rational parabolic subgroup of `G(𝔸)¹` lie in `P(F)`. -/
private theorem val_mem_rationalImage_of_mem {x : normOneSubgroup F G} (hx : x ∈ Γ) :
    x.val ∈ rationalImage F p := by
  obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := hx
  exact ⟨q, rfl⟩

/-- **Relative Iwasawa coordinates on `P(F) \ G(𝔸)¹`.** For a suitable Haar measure `da` on the
positive split factor `A_P^G` and every measurable `f ≥ 0` on `G(𝔸)` that is left invariant under
`P(F)`, the integral of `f` over `P(F) \ G(𝔸)¹` is the integral over `b ∈ A_P^G`, against
`δ_P(b)⁻¹ db`, of the integral over a fundamental domain of `M(F)` in `M(𝔸)¹` of the
radical-compact integral of `f` at `b m`. -/
theorem exists_lintegral_parabolicQuotient_eq :
    ∃ da : Measure B, da.IsHaarMeasure ∧ SigmaFinite da ∧
      ∀ f : Pts → ℝ≥0∞, Measurable f → (∀ g₀ ∈ rationalImage F p, ∀ x, f (g₀ * x) = f x) →
        ∫⁻ q, f (q.out : Pts) ∂LeftCosetSpace.haarQuotientMeasure Γ
            (isDiscrete_parabolicRationalNormOneSubgroup p) =
          ∫⁻ b, relativePositiveDensity p l a b *
            ∫⁻ m in fdM, fam.radicalCompactIntegral J hK f (mG (pp b.val) * mG m.val)
              ∂(Measure.haar : Measure M₁) ∂da := by
  obtain ⟨da, hda, hsf, -, -, -, -, hshell⟩ := fam.relativeCorootIwasawaMeasure J hK
  refine ⟨da, hda, hsf, fun f hf hinv => ?_⟩
  have : SigmaFinite da := hsf
  have := fam.isProbabilityMeasure_restrict_fundamentalDomain J
  have : IsFiniteMeasure (LeftCosetSpace.haarQuotientMeasure (rationalNormOneSubgroup F M)
      (isDiscrete_rationalNormOneSubgroup F M)) :=
    isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F M hM
  have : IsFiniteMeasure ((Measure.haar : Measure M₁).restrict fdM) :=
    isFiniteMeasure_restrict.mpr (LeftCosetSpace.haar_fundamentalDomain_ne_top _ _)
  have hδ : Measurable (relativePositiveDensity p l a) :=
    ENNReal.measurable_ofReal.comp ((continuous_inverseModulus l).measurable.comp
      ((positivePointMap F M (fam.A J) a).continuous.measurable.comp measurable_subtype_coe))
  have hinvΓ : ∀ g₀ ∈ Γ, ∀ m : normOneSubgroup F G, f (g₀ * m).val = f m.val :=
    fun g₀ hg₀ m => hinv _ (val_mem_rationalImage_of_mem fam J hg₀) _
  have hF : Measurable fun q : LeftCosetSpace Γ => f (q.out : Pts) :=
    LeftCosetSpace.measurable_out_of_invariant Γ (f := fun x : normOneSubgroup F G => f x.val)
      (hf.comp measurable_subtype_coe) hinvΓ
  rw [← hshell.lintegral_comp hF]
  let g : (N × (B × M₁)) × K → ℝ≥0∞ := fun z =>
    f (z.1.1.val * (mG (pp z.1.2.1.val) * mG z.1.2.2.val) * z.2.val)
  have hgz : ∀ z, f ((fam.characteristicShellCoordinates J hK z).out : Pts) = g z := by
    intro z
    have h := LeftCosetSpace.out_mk_of_invariant Γ (fun x : normOneSubgroup F G => f x.val) hinvΓ
      (normOneRelativeParabolicGroupCoordinates p u l hU a hM ha hK.isCompact z)
    rw [normOneRelativeParabolicGroupCoordinates_val] at h
    exact h
  have hy : Continuous fun bm : B × M₁ => mG (pp bm.1.val) * mG bm.2.val :=
    ((map F M G (l ≫ p)).continuous.comp ((positivePointMap F M (fam.A J) a).continuous.comp
      (continuous_subtype_val.comp continuous_fst))).mul
      ((map F M G (l ≫ p)).continuous.comp (continuous_subtype_val.comp continuous_snd))
  have hg : Measurable g :=
    hf.comp (((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).mul
      (hy.measurable.comp (measurable_snd.comp measurable_fst))).mul
        (measurable_subtype_coe.comp measurable_snd))
  let R : B × M₁ → ℝ≥0∞ := fun bm =>
    fam.radicalCompactIntegral J hK f (mG (pp bm.1.val) * mG bm.2.val)
  have hR : Measurable R := (fam.measurable_radicalCompactIntegral J hK hf).comp hy.measurable
  calc ∫⁻ z, f ((fam.characteristicShellCoordinates J hK z).out : Pts)
        ∂fam.characteristicShellCoordinateMeasure J hK dn da
      = ∫⁻ z, g z ∂((((dn).restrict fdN).prod ((da.withDensity (relativePositiveDensity p l a)).prod
          ((Measure.haar : Measure M₁).restrict fdM))).prod
            (compactHaarProbability F G K hK.isCompact)) := lintegral_congr hgz
    _ = ∫⁻ x, ∫⁻ κ, g (x, κ) ∂compactHaarProbability F G K hK.isCompact
          ∂(((dn).restrict fdN).prod ((da.withDensity (relativePositiveDensity p l a)).prod
            ((Measure.haar : Measure M₁).restrict fdM))) := lintegral_prod _ hg.aemeasurable
    _ = ∫⁻ bm, ∫⁻ n, ∫⁻ κ, g ((n, bm), κ) ∂compactHaarProbability F G K hK.isCompact
          ∂((dn).restrict fdN) ∂((da.withDensity (relativePositiveDensity p l a)).prod
            ((Measure.haar : Measure M₁).restrict fdM)) :=
        lintegral_prod_symm' _ hg.lintegral_prod_right'
    _ = ∫⁻ bm, R bm ∂((da.withDensity (relativePositiveDensity p l a)).prod
            ((Measure.haar : Measure M₁).restrict fdM)) := by
        refine lintegral_congr fun bm => lintegral_lintegral_swap ?_
        exact (hg.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable
    _ = ∫⁻ b, ∫⁻ m, R (b, m) ∂((Measure.haar : Measure M₁).restrict fdM)
          ∂(da.withDensity (relativePositiveDensity p l a)) := lintegral_prod _ hR.aemeasurable
    _ = _ := lintegral_withDensity_eq_lintegral_mul da hδ hR.lintegral_prod_right'

include hK in
/-- **Siegel bound for integrals over a rational parabolic quotient.** Let
`(T₁, k)` complete the torus of the Levi `M` to an algebraic Siegel setup. There are a compact set
`Ω_N ⊆ U(𝔸)`, a chamber threshold `t`, a compact set `Ω_M ⊆ M(𝔸)`, an exponent `d`, a finite
constant `L` and a Haar measure `da` on `A_P^G` such that the following holds for every measurable
`f ≥ 0` on `G(𝔸)` that is left invariant under `P(F)` and every `Φ ≥ 0` on `A_P^G`: if
`f(n b a y k) ≤ Φ(b) δ_{B_M}(a) σ(a)^{-d}` whenever `n ∈ Ω_N`, `b ∈ A_P^G`, `a` lies in the
chamber of the Siegel torus of `M` with threshold `t`, `y ∈ Ω_M` and `k ∈ K`, then the integral of
`f` over `P(F) \ G(𝔸)¹` is at most `L ∫ δ_P(b)⁻¹ Φ(b) db`. -/
theorem exists_parabolicQuotient_lintegral_le
    (hsetupM : AdelicSiegelFactors.IsSiegelAlgebraicSetup F M fam.T (fam.torus J) fam.ν T₁ k) :
    ∃ (ΩN : Set N) (t : ℝ≥0ˣ) (ΩM : Set (AdelicGroupPoints F M)) (d : ℕ) (L : ℝ≥0∞)
      (da : Measure B), IsCompact ΩN ∧ IsCompact ΩM ∧ L < ∞ ∧ da.IsHaarMeasure ∧ SigmaFinite da ∧
      ∀ f : Pts → ℝ≥0∞, Measurable f → (∀ g₀ ∈ rationalImage F p, ∀ x, f (g₀ * x) = f x) →
      ∀ Φ : B → ℝ≥0∞,
        (∀ n ∈ ΩN, ∀ b : B, ∀ x ∈ chamberM t, ∀ y ∈ ΩM, ∀ κ ∈ K,
          f (n.val * (mG (pp b.val) * mG (bM x * y)) * κ) ≤
            Φ b * (siegelModulusNN (i := fam.torus J) (ν := fam.ν) (j := k) x : ℝ≥0∞) *
              ENNReal.ofReal ((σM x)⁻¹ ^ d)) →
        ∫⁻ q, f (q.out : Pts) ∂LeftCosetSpace.haarQuotientMeasure Γ
            (isDiscrete_parabolicRationalNormOneSubgroup p) ≤
          L * ∫⁻ b, relativePositiveDensity p l a b * Φ b ∂da := by
  obtain ⟨da, hda, hsf, hcoord⟩ := fam.exists_lintegral_parabolicQuotient_eq J hK
  obtain ⟨C, t, W, d, L, hW, -, hL, hBound⟩ :=
    exists_normOneSiegelIntegralBound (fam.torus J) fam.ν k hM hsetupM
  obtain ⟨S, hS, hSmem⟩ := exists_isCompact_conj_unipotent_of_generic (fam.torus J) fam.ν k hM
    (fam.isMaximalSplitTorus_torus J) (fam.isGenericCocharacter_torus J) C.omegaN
    C.compact_omegaN t
  have hUg := (fam.isUnipotentRadical J).isGeometricUnipotentRadical
  obtain ⟨ΩN, hΩN, hcov⟩ := AdelicSubgroupPoints.exists_isCompact_rational_mul_mem_range F (u ≫ p)
    hUg.2.1 hUg.2.2.1 hUg.2.2.2.1
  let iN := map F _ M (Standard.unipotentHom (fam.torus J) fam.ν ∅)
  let iM := map F _ M (Standard.leviHom (fam.torus J) fam.ν ∅)
  let m₁ (m : normOneSubgroup F (Standard.leviScheme (fam.torus J) fam.ν ∅)) :
      AdelicGroupPoints F M := iM m.val
  let ΩM : Set (AdelicGroupPoints F M) :=
    S * (m₁ '' C.omegaM) * (C.compactSubgroup : Set (AdelicGroupPoints F M)) * W
  have hΩM : IsCompact ΩM :=
    ((hS.mul (C.compact_omegaM.image (iM.continuous.comp continuous_subtype_val))).mul
      C.compact_compactSubgroup).mul hW.isCompact
  refine ⟨ΩN, t, ΩM, d, L, da, hΩN, hΩM, hL, hda, hsf, fun f hf hinv Φ hΦ => ?_⟩
  have hb : ∀ b : B, ∫⁻ m in fdM, fam.radicalCompactIntegral J hK f (mG (pp b.val) * mG m.val)
      ∂(Measure.haar : Measure M₁) ≤ Φ b * L := by
    intro b
    let Fb : AdelicGroupPoints F M → ℝ≥0∞ := fun m =>
      fam.radicalCompactIntegral J hK f (mG (pp b.val) * mG m)
    have hFb : Measurable Fb := (fam.measurable_radicalCompactIntegral J hK hf).comp
      (continuous_const.mul (map F M G (l ≫ p)).continuous).measurable
    have hFbinv : ∀ q ∈ AdelicGroupPoints.rationalSubgroup F M, ∀ m, Fb (q * m) = Fb m := by
      intro q hq m
      have hmul : mG (pp b.val) * mG (q * m) = mG q * (mG (pp b.val) * mG m) := by
        rw [map_mul, ← mul_assoc, ← map_mul,
          (positivePointMap_commute F M (fam.A J) a ha.1.2 b.val q).eq, map_mul, mul_assoc]
      change fam.radicalCompactIntegral J hK f (mG (pp b.val) * mG (q * m)) = _
      rw [hmul]
      exact fam.radicalCompactIntegral_rational_mul J hK hf hinv hq _
    have hChart : ∀ x ∈ chamberM t, ∀ n ∈ C.omegaN, ∀ m ∈ C.omegaM, ∀ u' ∈ C.compactSubgroup,
        ∀ v ∈ W, Fb (iN n * m₁ m * bM x * u' * v) ≤
          Φ b * (siegelModulusNN (i := fam.torus J) (ν := fam.ν) (j := k) x : ℝ≥0∞) *
            ENNReal.ofReal ((σM x)⁻¹ ^ d) := by
      intro x hx n hn m hm u' hu v hv
      have hcomm : Commute (bM x) (m₁ m) := by
        change Commute (map F T₁.toGrp M (CommGroupScheme.groupHom k ≫ fam.torus J) x.val) (m₁ m)
        rw [map_comp_apply_of_hom]
        exact hsetupM.commute_torus_minimalLevi F M fam.T (fam.torus J) fam.ν T₁ k
          (map F T₁.toGrp fam.T.toGrp (CommGroupScheme.groupHom k) x.val) m.val
      let y := (bM x)⁻¹ * iN n * bM x * m₁ m * u' * v
      have hy : y ∈ ΩM :=
        Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (hSmem n hn x hx) ⟨m, hm, rfl⟩) hu) hv
      have hprod : iN n * m₁ m * bM x * u' * v = bM x * y := by
        calc iN n * m₁ m * bM x * u' * v = iN n * (m₁ m * bM x) * u' * v := by
              rw [mul_assoc (iN n)]
          _ = iN n * (bM x * m₁ m) * u' * v := by rw [← hcomm.eq]
          _ = bM x * y := by simp only [y, mul_assoc, mul_inv_cancel_left]
      rw [hprod]
      exact fam.radicalCompactIntegral_le J hK hinv hcov
        (fun n' hn' κ hκ => hΦ n' hn' b x hx y hy κ hκ)
    calc ∫⁻ m in fdM, fam.radicalCompactIntegral J hK f (mG (pp b.val) * mG m.val)
          ∂(Measure.haar : Measure M₁)
        = ∫⁻ q : NormOneRationalQuotient F M, Fb q.out.val
            ∂normOneRationalQuotientHaarMeasure F M :=
          (LeftCosetSpace.lintegral_discreteQuotientMeasure (rationalNormOneSubgroup F M)
            (isDiscrete_rationalNormOneSubgroup F M) Measure.haar (hFb.comp measurable_subtype_coe)
            (fun g₀ hg₀ m => hFbinv _ (rationalNormOneSubgroupInclusion F M ⟨g₀, hg₀⟩).property
              _)).symm
      _ ≤ Φ b * L := hBound Fb hFb hFbinv (Φ b) hChart
  rw [hcoord f hf hinv]
  calc ∫⁻ b, relativePositiveDensity p l a b *
        ∫⁻ m in fdM, fam.radicalCompactIntegral J hK f (mG (pp b.val) * mG m.val)
          ∂(Measure.haar : Measure M₁) ∂da
      ≤ ∫⁻ b, relativePositiveDensity p l a b * (Φ b * L) ∂da :=
        lintegral_mono fun b => by gcongr; exact hb b
    _ = L * ∫⁻ b, relativePositiveDensity p l a b * Φ b ∂da := by
        rw [← lintegral_const_mul' L _ hL.ne]
        exact lintegral_congr fun b => by ring

end Langlands.Global.StandardParabolicFamily
