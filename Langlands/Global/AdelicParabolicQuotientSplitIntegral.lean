import Langlands.Global.AdelicRelativeTruncationGammaTermCoordinates
import Langlands.Global.AdelicParabolicQuotientSiegelBound
import Langlands.Global.AdelicTwistedPairingSplitIntegral

/-! # Integration over `P(F) \ G(𝔸)¹` with the split component outside

For a standard parabolic subgroup `P = M U` of a standard parabolic family and an Iwasawa compact
subgroup `K`, the integral over `P(F) \ G(𝔸)¹` of a function that is left invariant under `P(F)`
and `U(𝔸)` is an integral over the coroot coordinates `x` of the relative positive split component
`A_P^G`, against the modular density, of the integral over `M(F) \ M(𝔸)¹ × K`
(`exists_integral_parabolicQuotient_eq_split`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints AdelicGroupPoints.ParabolicIwasawaMeasure
  PositiveRealTorus AdelicSubgroupPoints

section Abstract

variable {N B M K : Type*} [MeasurableSpace N] [MeasurableSpace B] [MeasurableSpace M]
  [MeasurableSpace K]

/-- **Iterated integration with the second coordinate outside.** Let `Φ` be integrable on
`(N × (B × M)) × K` for a product measure `(dn × (db × dm)) × dk` with `dn` a probability measure
and `db`, `dm`, `dk` s-finite, and suppose `Φ((n, (b, m)), k) = g(b)(m, k)` does not depend on
`n`. Then `g(b)` is integrable on `M × K` for almost every `b`, and the integral of `Φ` is the
integral over `b` of the integrals of `g(b)`. -/
theorem integral_shell_eq_integral_split (dn : Measure N) (db : Measure B) (dm : Measure M)
    (dk : Measure K) [IsProbabilityMeasure dn] [SFinite db] [SFinite dm] [SFinite dk]
    {Φ : (N × (B × M)) × K → ℂ} (hΦ : Integrable Φ ((dn.prod (db.prod dm)).prod dk))
    (g : B → M × K → ℂ) (hg : ∀ z, Φ z = g z.1.2.1 (z.1.2.2, z.2)) :
    (∀ᵐ b ∂db, Integrable (g b) (dm.prod dk)) ∧
      ∫ z, Φ z ∂((dn.prod (db.prod dm)).prod dk) = ∫ b, ∫ y, g b y ∂(dm.prod dk) ∂db := by
  let e : (N × (B × M)) × K ≃ᵐ N × (B × (M × K)) :=
    MeasurableEquiv.prodAssoc.trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl N) MeasurableEquiv.prodAssoc)
  have he : MeasurePreserving e ((dn.prod (db.prod dm)).prod dk)
      (dn.prod (db.prod (dm.prod dk))) := by
    have h1 := measurePreserving_prodAssoc dn (db.prod dm) dk
    have h2 := (MeasurePreserving.id dn).prod (measurePreserving_prodAssoc db dm dk)
    exact h2.comp h1
  let Ψ : N × (B × (M × K)) → ℂ := fun w => g w.2.1 w.2.2
  have hΨ : Ψ ∘ e = Φ := by
    funext z
    exact (hg z).symm
  have hint : Integrable Ψ (dn.prod (db.prod (dm.prod dk))) :=
    (he.integrable_comp_emb e.measurableEmbedding).mp (hΨ ▸ hΦ)
  have hG : Integrable (fun w : B × (M × K) => g w.1 w.2) (db.prod (dm.prod dk)) := by
    obtain ⟨n, hn⟩ := (hint.prod_right_ae).exists
    exact hn
  refine ⟨hG.prod_right_ae, ?_⟩
  have h1 : ∫ z, Φ z ∂((dn.prod (db.prod dm)).prod dk) =
      ∫ w, Ψ w ∂(dn.prod (db.prod (dm.prod dk))) := by
    rw [← hΨ]
    exact he.integral_comp' Ψ
  rw [h1, integral_prod Ψ hint]
  simp only [Ψ, integral_const, probReal_univ, one_smul]
  exact integral_prod _ hG

end Abstract

/-- Almost everywhere statements for a positive multiple of a measure hold for the measure. -/
theorem ae_of_ae_nnreal_smul {X : Type*} [MeasurableSpace X] {meas : Measure X} {c : ℝ≥0}
    (hc : 0 < c) {P : X → Prop} (h : ∀ᵐ x ∂(c • meas), P x) : ∀ᵐ x ∂meas, P x := by
  rw [ae_iff] at h ⊢
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (ENNReal.coe_ne_zero.mpr hc.ne')

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

local notation "Pts" => AdelicGroupPoints F G
local notation "M" => fam.M J
local notation "p" => fam.p J
local notation "l" => fam.l J
local notation "u" => fam.iU J
local notation "a" => fam.a J
set_option quotPrecheck false in
local notation "hM" => (fam.isCompatible J).levi.isConnectedReductive
local notation "rad" => SubgroupFunctor.range (u ≫ p)
local notation "N" => AdelicSubgroupPoints.adelicPoints F G rad
local notation "ΓN" => AdelicSubgroupPoints.rationalSubgroup F G rad
local notation "B" => relativePositiveSubgroup (l ≫ p) a
local notation "M₁" => normOneSubgroup F M
local notation "Γ" => parabolicRationalNormOneSubgroup p
local notation "dn" => AdelicSubgroupPoints.normalizedHaarMeasure F G rad
local notation "mG" => map F M G (l ≫ p)
local notation "eB" => fam.relativeSplitCoordinatesEquiv J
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
local instance : IsClosedImmersion (u ≫ p).hom.hom.left := fam.closedU J
local instance splitRadicalPointsClosed : IsClosed (N : Set Pts) :=
  AdelicSubgroupPoints.isClosed_adelicPoints_range F G (u ≫ p)
local instance : LocallyCompactSpace N := (splitRadicalPointsClosed fam J).locallyCompactSpace
local instance : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G rad) :=
  fam.compactSpace_radicalRationalQuotient J

/-- The measure on `M(𝔸)¹ × K` used for the inner integral: Haar measure on the chosen
fundamental domain of `M(F)` in `M(𝔸)¹`, times the Haar probability measure of `K`. -/
def leviCompactMeasure : Measure (M₁ × K) :=
  ((Measure.haar : Measure M₁).restrict fdM).prod (compactHaarProbability F G K hK.isCompact)

/-- **Integration over `P(F) \ G(𝔸)¹` with the split component outside.** There is a constant
`c > 0` such that for every measurable function `f` on `G(𝔸)` that is left invariant under `P(F)`
and under `U(𝔸)` and integrable on `P(F) \ G(𝔸)¹` (for the quotient of the Haar measure), the
function `(m, κ) ↦ f(b(x) m κ)` is integrable on `M(𝔸)¹ × K` (`leviCompactMeasure`) for almost
every coroot coordinate vector `x` of the relative positive split component, `b(x)` the split
point with these coordinates, and
`∫_{P(F) \ G(𝔸)¹} f = c ∫ δ(x) (∫ f(b(x) m κ) d(m, κ)) dx`
with the modular density `δ` in coroot coordinates (`relativeSplitCoordinateDensity`). -/
theorem exists_integral_parabolicQuotient_eq_split :
    ∃ c : ℝ≥0, 0 < c ∧
      ∀ f : Pts → ℂ, Measurable f → (∀ g₀ ∈ rationalImage F p, ∀ x, f (g₀ * x) = f x) →
        (∀ (n : N) (x : Pts), f (n.val * x) = f x) →
        Integrable (fun q : LeftCosetSpace Γ => f ((q.out : normOneSubgroup F G) : Pts))
          (LeftCosetSpace.haarQuotientMeasure Γ (isDiscrete_parabolicRationalNormOneSubgroup p)) →
        (∀ᵐ x ∂(volume : Measure (fam.relativeSimpleRoots J → ℝ)),
          Integrable (fun y : M₁ × K =>
            f (fam.relativeSplitPoint J ((eB).symm x) * (mG y.1.val * y.2.val)))
            (fam.leviCompactMeasure J hK)) ∧
        ∫ q, f ((q.out : normOneSubgroup F G) : Pts)
            ∂(LeftCosetSpace.haarQuotientMeasure Γ
              (isDiscrete_parabolicRationalNormOneSubgroup p)) =
          (c : ℝ) * ∫ x, (fam.relativeSplitCoordinateDensity J x).toReal *
            ∫ y, f (fam.relativeSplitPoint J ((eB).symm x) * (mG y.1.val * y.2.val))
              ∂(fam.leviCompactMeasure J hK) := by
  obtain ⟨da, hda, hsf, ⟨c, hc, hchart⟩, hshell⟩ :=
    fam.integral_parabolicQuotient_eq_shellCoordinates J hK
  refine ⟨c, hc, fun f hf hinv hN hint => ?_⟩
  have : SigmaFinite da := hsf
  have := fam.isProbabilityMeasure_restrict_fundamentalDomain J
  have : IsFiniteMeasure (LeftCosetSpace.haarQuotientMeasure (rationalNormOneSubgroup F M)
      (isDiscrete_rationalNormOneSubgroup F M)) :=
    AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F M hM
  have : IsFiniteMeasure ((Measure.haar : Measure M₁).restrict fdM) :=
    isFiniteMeasure_restrict.mpr (LeftCosetSpace.haar_fundamentalDomain_ne_top _ _)
  let f₁ : normOneSubgroup F G → ℂ := fun x => f x.val
  have hf₁ : Measurable f₁ := hf.comp measurable_subtype_coe
  have hΓ : ∀ {x : normOneSubgroup F G}, x ∈ Γ → x.val ∈ rationalImage F p := by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨q, rfl⟩
  have hinv₁ : ∀ (r : parabolicRationalNormOneSubgroup p) (x : normOneSubgroup F G),
      f₁ ((r : normOneSubgroup F G) * x) = f₁ x := fun r x => hinv _ (hΓ r.2) _
  obtain ⟨hI, hE⟩ := hshell f₁ hf₁ hinv₁ hint
  let g : B → M₁ × K → ℂ := fun b y => f (fam.relativeSplitPoint J b * (mG y.1.val * y.2.val))
  have hgz : ∀ z, f₁ (fam.shellGroupCoordinates J hK z) = g z.1.2.1 (z.1.2.2, z.2) := by
    intro z
    change f (normOneRelativeParabolicGroupCoordinates p u l (fam.isUnipotentRadical J) a hM
      (fam.isCompatible J).splitComponent hK.isCompact z).val = _
    rw [normOneRelativeParabolicGroupCoordinates_val, mul_assoc, hN, mul_assoc]
    rfl
  obtain ⟨hae, heq⟩ := integral_shell_eq_integral_split ((dn).restrict fdN)
    (da.withDensity (relativePositiveDensity p l a)) ((Measure.haar : Measure M₁).restrict fdM)
    (compactHaarProbability F G K hK.isCompact) hI g hgz
  have hδ : Measurable (relativePositiveDensity p l a) :=
    ENNReal.measurable_ofReal.comp ((continuous_inverseModulus l).measurable.comp
      ((positivePointMap F M (fam.A J) a).continuous.measurable.comp measurable_subtype_coe))
  have hW : MeasurePreserving (eB).symm.toMeasurableEquiv
      ((c • (volume : Measure (fam.relativeSimpleRoots J → ℝ))).withDensity
        (fam.relativeSplitCoordinateDensity J))
      (da.withDensity (relativePositiveDensity p l a)) :=
    measurePreserving_withDensity_comp hchart hδ
  constructor
  · have h1 := hW.quasiMeasurePreserving.ae hae
    have h2 := (ae_withDensity_iff (fam.measurable_relativeSplitCoordinateDensity J)).mp h1
    refine (ae_of_ae_nnreal_smul hc h2).mono fun x hx => hx ?_
    rw [fam.relativeSplitCoordinateDensity_eq J x]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  · rw [hE]
    refine heq.trans ?_
    exact fam.integral_relativePositive_eq_coroot J da hchart
      (fun b => ∫ y, g b y ∂(fam.leviCompactMeasure J hK))

end Langlands.Global.StandardParabolicFamily
