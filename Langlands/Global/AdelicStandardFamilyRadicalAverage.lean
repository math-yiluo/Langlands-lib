import Langlands.Global.AdelicIwasawaRadicalAverage
import Langlands.Global.AdelicIwasawaDiscreteLeviQuotient
import Langlands.Global.AdelicParabolicConstantTermTests
import Langlands.Global.AdelicParabolicQuotientSiegelBound
import Langlands.Global.AdelicIntertwiningStabilizer
import Langlands.Global.AdelicRelativeTruncationGammaTermUnfolding
import Langlands.Representation.Plancherel.ParabolicRepresentedComparison

/-! # Replacing a factor in a parabolic quotient integral by its constant term -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints ParabolicIwasawaMeasure
  Langlands.Automorphic.GroupSchemeFunctions EisensteinConstantTerm

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {Q R : StandardIndex F G fam.i fam.ν}

local notation "Pts" => AdelicGroupPoints F G
local notation "U" => SubgroupFunctor.range (fam.iU R ≫ fam.p R)
local notation "N" => AdelicSubgroupPoints.adelicPoints F G U
local notation "Δ" => AdelicSubgroupPoints.rationalSubgroup F G U
local notation "Γ" => rationalImage F (fam.p R)
local notation "ΓQ" => parabolicQuotientSubgroup F (fam.p Q) (fam.iU Q) (fam.l Q)
local notation "Mₐ" => AdelicGroupPoints F (fam.M R)
local notation "ι" => map F (fam.M R) G (fam.l R ≫ fam.p R)
local notation "μR" => (LeftCosetSpace.discreteQuotientMeasure Γ
  (IsDiscrete.mono (isDiscrete_rationalSubgroup F G) (rationalImage_le_rationalSubgroup (fam.p R)))
  (Measure.haar : Measure Pts))

local instance : IsClosed (N : Set Pts) :=
  AdelicSubgroupPoints.isClosed_adelicPoints_range F G (fam.iU R ≫ fam.p R)

private theorem rationalImage_le_adelicRange :
    Γ ≤ (map F (fam.P R) G (fam.p R)).toMonoidHom.range := by
  rintro g ⟨q, rfl⟩
  exact ⟨rational F (fam.P R) q, rfl⟩

private theorem rationalLevi_mem_rationalImage :
    ∀ m ∈ rationalSubgroup F (fam.M R),
      (map F (fam.P R) G (fam.p R)).toMonoidHom
        ((map F (fam.M R) (fam.P R) (fam.l R)).toMonoidHom m) ∈ Γ := by
  rintro m ⟨q, rfl⟩
  change map F (fam.P R) G (fam.p R) (map F (fam.M R) (fam.P R) (fam.l R)
    (rational F (fam.M R) q)) ∈ Γ
  rw [← InducedInnerProductIntegrable.map_comp_apply]
  exact rationalImage_comp_le (fam.l R) (fam.p R) ⟨q, rfl⟩

private theorem mem_rationalRadical_iff (u : N) : u ∈ Δ ↔ u.val ∈ Γ := by
  constructor
  · intro hu
    exact rationalImage_comp_le (fam.iU R) (fam.p R)
      ((mem_rationalSubgroup_range_iff (fam.iU R ≫ fam.p R) u).mp hu)
  · intro hu
    obtain ⟨x, hx⟩ := rationalImage_le_rationalSubgroup (fam.p R) hu
    have hx' : rational F G x = u.val := hx
    have hmem : x ∈ AdelicSubgroupPoints.rationalPoints F G U := by
      refine (rational_mem_adelicPoints_range_iff (fam.closedU R) x).mp ?_
      rw [hx']
      exact u.2
    exact ⟨⟨x, hmem⟩, Subtype.ext hx'⟩

set_option maxHeartbeats 1600000 in
/-- On `R(F) \ G(𝔸)`, a pairing with a left `U_R(𝔸)`-invariant first factor is preserved by
taking the constant term of the second factor along `R`. -/
theorem integrable_and_integral_mul_conj_constantTerm (hRQ : R ≤ Q)
    {K : Subgroup Pts} (hKc : IsCompact (K : Set Pts))
    (μM : Measure (AdelicGroupPoints F (fam.M R))) [μM.IsHaarMeasure]
    (hμM : IsIwasawaCompatibleMeasure K hKc (fam.p R) (fam.iU R) (fam.l R) μM)
    {f ψ : Pts → ℂ} (hfm : Measurable f) (hψc : Continuous ψ)
    (hfΓ : ∀ d ∈ Γ, ∀ g, f (d * g) = f g)
    (hfN : ∀ (u : N) (g : Pts), f (u.val * g) = f g)
    (hψ : IsLeftInvariantUnder F G ΓQ ψ)
    (hint : Integrable (fun q : LeftCosetSpace Γ => f q.out * (starRingEnd ℂ) (ψ q.out)) μR) :
    Integrable (fun q : LeftCosetSpace Γ =>
      f q.out * (starRingEnd ℂ) (fam.constantTerm R ψ q.out)) μR ∧
      ∫ q : LeftCosetSpace Γ, f q.out * (starRingEnd ℂ) (fam.constantTerm R ψ q.out) ∂μR =
        ∫ q : LeftCosetSpace Γ, f q.out * (starRingEnd ℂ) (ψ q.out) ∂μR := by
  let : IsClosedImmersion (fam.p R).hom.hom.left := fam.isClosedImmersion_p R
  let : IsClosedImmersion (fam.iU R ≫ fam.p R).hom.hom.left := fam.closedU R
  let r : ParabolicRootPresentation (fam.p R) (fam.l R) (fam.a R) :=
    ⟨⟨fam.T, fam.i, fam.ν, R.val, fam.f R⟩, fam.isCompatible R⟩
  let : IsIso (subgroupMultiplication (fam.l R) (fam.iU R)) :=
    Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication r fam.connectedReductive
      (fam.isUnipotentRadical R)
  obtain ⟨hc, hinv⟩ := fam.constantTerm_continuous_and_invariant hRQ hψc hψ
  have hψΓ : ∀ d ∈ Γ, ∀ g, ψ (d * g) = ψ g :=
    fun d hd g => hψ d (fam.rationalImage_le_parabolicQuotientSubgroup_of_le hRQ hd) g
  have hψUΓ : ∀ d ∈ Γ, ∀ g, fam.constantTerm R ψ (d * g) = fam.constantTerm R ψ g :=
    fun d hd g => hinv d (fam.rationalImage_le_parabolicQuotientSubgroup_of_le le_rfl hd) g
  have hψUN (u : N) (g : Pts) : fam.constantTerm R ψ (u.val * g) = fam.constantTerm R ψ g :=
    hinv u.val ((le_sup_left : N ≤ _) u.2) g
  have hψU (g : Pts) : fam.constantTerm R ψ g = ∫ u, ψ (u.val * g)
      ∂(Measure.restrict (AdelicSubgroupPoints.normalizedHaarMeasure F G U)
        (LeftCosetSpace.fundamentalDomain Δ
          (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G U))) := by
    rw [fam.constantTerm_eq_integral_radicalIntegrand hRQ hψ g,
      normalizedRationalQuotientHaarMeasure_eq_quotientMeasure]
    rw [LeftCosetSpace.integral_quotientMeasure]
    · rfl
    · have hcont : Continuous (fam.radicalIntegrand hRQ hψ g) := by
        rw [← (LeftCosetSpace.isOpenQuotientMap_mk Δ).continuous_comp_iff]
        exact hψc.comp (continuous_subtype_val.mul continuous_const)
      let : BorelSpace (AdelicSubgroupPoints.RationalQuotient F G U) :=
        AdelicSubgroupPoints.rationalQuotientBorelSpace F G U
      exact hcont.measurable.aestronglyMeasurable
  exact integrable_and_integral_mul_conj_radicalAverage (fam.p R) (fam.iU R) (fam.l R)
    (fam.isUnipotentRadical R) μM hKc hμM Γ (rationalImage_le_rationalSubgroup (fam.p R))
    (rationalImage_le_adelicRange fam) (rationalLevi_mem_rationalImage fam) Δ
    (mem_rationalRadical_iff fam)
    (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G U)
    (fam.isProbabilityMeasure_restrict_fundamentalDomain R)
    hfm hψc.measurable hc.measurable hfΓ hψΓ hψUΓ hfN hψUN hψU hint

set_option maxHeartbeats 1600000 in
/-- On `R(F) \ G(𝔸)`, the integral of a left `U_R(𝔸)`-invariant function is its Iwasawa integral
over the compact subgroup and the full rational Levi quotient, with inverse modulus. -/
theorem integrable_integral_rationalImage_iff_levi
    {K : Subgroup Pts} (hKc : IsCompact (K : Set Pts))
    (μM : Measure Mₐ) [μM.IsHaarMeasure]
    (hμM : IsIwasawaCompatibleMeasure K hKc (fam.p R) (fam.iU R) (fam.l R) μM)
    {f : Pts → ℂ} (hfm : Measurable f)
    (hfΓ : ∀ d ∈ Γ, ∀ g, f (d * g) = f g)
    (hfN : ∀ (u : N) (g : Pts), f (u.val * g) = f g) :
    let μK := compactHaarProbability F G K hKc
    let μQ := LeftCosetSpace.discreteQuotientMeasure (rationalSubgroup F (fam.M R))
      (isDiscrete_rationalSubgroup F (fam.M R)) μM
    (Integrable (fun q : LeftCosetSpace Γ => f q.out) μR ↔
      Integrable (fun z : K × RationalQuotient F (fam.M R) =>
        (inverseModulus (fam.l R) z.2.out : ℂ) * f (ι z.2.out * z.1.val)) (μK.prod μQ)) ∧
      ∫ q : LeftCosetSpace Γ, f q.out ∂μR =
        ∫ z : K × RationalQuotient F (fam.M R),
          (inverseModulus (fam.l R) z.2.out : ℂ) * f (ι z.2.out * z.1.val) ∂(μK.prod μQ) := by
  let : IsClosedImmersion (fam.p R).hom.hom.left := fam.isClosedImmersion_p R
  let : IsClosedImmersion (fam.iU R ≫ fam.p R).hom.hom.left := fam.closedU R
  let r : ParabolicRootPresentation (fam.p R) (fam.l R) (fam.a R) :=
    ⟨⟨fam.T, fam.i, fam.ν, R.val, fam.f R⟩, fam.isCompatible R⟩
  let : IsIso (subgroupMultiplication (fam.l R) (fam.iU R)) :=
    Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication r fam.connectedReductive
      (fam.isUnipotentRadical R)
  have hU := fam.isUnipotentRadical R
  have hproj : ∀ x : AdelicGroupPoints F (fam.P R),
      (map F (fam.P R) G (fam.p R)).toMonoidHom x ∈ Γ →
      (map F (fam.P R) (fam.M R)
        (leviRetraction (fam.l R) (fam.iU R) hU.1.isNormal)).toMonoidHom x ∈
        rationalSubgroup F (fam.M R) := by
    intro x hx
    obtain ⟨q, hq⟩ := hx
    have hx' : x = rational F (fam.P R) q :=
      (isClosedEmbedding_map F (fam.P R) G (fam.p R)).injective hq.symm
    rw [hx']
    exact proj_mem_rationalSubgroup (fam.iU R) (fam.l R) hU ⟨q, rfl⟩
  simp only [InducedInnerProductIntegrable.map_comp_apply]
  exact integrable_integral_quotient_iff_levi (fam.p R) (fam.iU R) (fam.l R) hU μM hKc hμM Γ
    (rationalImage_le_rationalSubgroup (fam.p R)) (rationalImage_le_adelicRange fam)
    (rationalSubgroup F (fam.M R)) (isDiscrete_rationalSubgroup F (fam.M R)) le_rfl
    (rationalLevi_mem_rationalImage fam) hproj Δ (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G U)
    (mem_rationalRadical_iff fam) (fam.isProbabilityMeasure_restrict_fundamentalDomain R)
    f hfm hfΓ hfN

set_option maxHeartbeats 1600000 in
/-- Integrate a function on `R(F) \ G(𝔸)` in the Iwasawa coordinates of a containing
standard parabolic `Q`. The Levi subgroup used for the quotient is the inverse image of
`R(F)` in the rational points of `M_Q`. -/
theorem integrable_integral_rationalImage_iff_levi_of_le (hRQ : R ≤ Q)
    {K : Subgroup Pts} (hKc : IsCompact (K : Set Pts))
    (μM : Measure (AdelicGroupPoints F (fam.M Q))) [μM.IsHaarMeasure]
    (hμM : IsIwasawaCompatibleMeasure K hKc (fam.p Q) (fam.iU Q) (fam.l Q) μM)
    (ΓM : Subgroup (AdelicGroupPoints F (fam.M Q)))
    (hΓMr : ΓM ≤ rationalSubgroup F (fam.M Q))
    (hΓM : ∀ m ∈ rationalSubgroup F (fam.M Q),
      m ∈ ΓM ↔ map F (fam.M Q) G (fam.l Q ≫ fam.p Q) m ∈ Γ)
    {f : Pts → ℂ} (hfm : Measurable f)
    (hfΓ : ∀ d ∈ Γ, ∀ g, f (d * g) = f g)
    (hfN : ∀ (u : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range (fam.iU Q ≫ fam.p Q))) (g : Pts), f (u.val * g) = f g) :
    let μK := compactHaarProbability F G K hKc
    let μQ := LeftCosetSpace.discreteQuotientMeasure ΓM
      ((isDiscrete_rationalSubgroup F (fam.M Q)).mono hΓMr) μM
    (Integrable (fun q : LeftCosetSpace Γ => f q.out) μR ↔
      Integrable (fun z : K × LeftCosetSpace ΓM =>
        (inverseModulus (fam.l Q) z.2.out : ℂ) *
          f (map F (fam.M Q) G (fam.l Q ≫ fam.p Q) z.2.out * z.1.val)) (μK.prod μQ)) ∧
      ∫ q : LeftCosetSpace Γ, f q.out ∂μR =
        ∫ z : K × LeftCosetSpace ΓM,
          (inverseModulus (fam.l Q) z.2.out : ℂ) *
            f (map F (fam.M Q) G (fam.l Q ≫ fam.p Q) z.2.out * z.1.val) ∂(μK.prod μQ) := by
  let : IsClosedImmersion (fam.p Q).hom.hom.left := fam.isClosedImmersion_p Q
  let : IsClosedImmersion (fam.iU Q ≫ fam.p Q).hom.hom.left := fam.closedU Q
  let r : ParabolicRootPresentation (fam.p Q) (fam.l Q) (fam.a Q) :=
    ⟨⟨fam.T, fam.i, fam.ν, Q.val, fam.f Q⟩, fam.isCompatible Q⟩
  let : IsIso (subgroupMultiplication (fam.l Q) (fam.iU Q)) :=
    Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication r fam.connectedReductive
      (fam.isUnipotentRadical Q)
  let NQ := SubgroupFunctor.range (fam.iU Q ≫ fam.p Q)
  let ΔQ := AdelicSubgroupPoints.rationalSubgroup F G NQ
  let hU := fam.isUnipotentRadical Q
  have hΓQ : Γ ≤ rationalImage F (fam.p Q) :=
    rationalImage_le_of_range_le _ _ ((fam.le_iff_range_le R Q).mp hRQ)
  have hΓp : Γ ≤ (map F (fam.P Q) G (fam.p Q)).toMonoidHom.range :=
    hΓQ.trans (rationalImage_le_adelicRange (R := Q) fam)
  have hLevi : ∀ m ∈ ΓM, (map F (fam.P Q) G (fam.p Q)).toMonoidHom
      ((map F (fam.M Q) (fam.P Q) (fam.l Q)).toMonoidHom m) ∈ Γ := by
    intro m hm
    change map F (fam.P Q) G (fam.p Q) (map F (fam.M Q) (fam.P Q) (fam.l Q) m) ∈ Γ
    rw [← InducedInnerProductIntegrable.map_comp_apply]
    exact (hΓM m (hΓMr hm)).mp hm
  have hproj : ∀ x : AdelicGroupPoints F (fam.P Q),
      (map F (fam.P Q) G (fam.p Q)).toMonoidHom x ∈ Γ →
      (map F (fam.P Q) (fam.M Q)
        (leviRetraction (fam.l Q) (fam.iU Q) hU.1.isNormal)).toMonoidHom x ∈ ΓM := by
    intro x hx
    obtain ⟨m, _, ⟨u, rfl⟩, heq⟩ :=
      fam.exists_rationalRadical_mul_levi Q (hΓQ hx)
    let mu := map F (fam.U Q) (fam.P Q) (fam.iU Q) (rational F (fam.U Q) u)
    let ml := map F (fam.M Q) (fam.P Q) (fam.l Q) (rational F (fam.M Q) m)
    have hx' : x = mu * ml := by
      apply (isClosedEmbedding_map F (fam.P Q) G (fam.p Q)).injective
      change map F (fam.P Q) G (fam.p Q) x =
        map F (fam.U Q) G (fam.iU Q ≫ fam.p Q) (rational F (fam.U Q) u) *
          map F (fam.M Q) G (fam.l Q ≫ fam.p Q) (rational F (fam.M Q) m) at heq
      simpa only [mu, ml, map_mul, ← InducedInnerProductIntegrable.map_comp_apply] using heq
    let pM := map F (fam.P Q) (fam.M Q) (leviRetraction (fam.l Q) (fam.iU Q) hU.1.isNormal)
    have hmu : pM mu = 1 :=
      (comp_leviRetraction_eq_one_iff (fam.l Q) (fam.iU Q) hU.1.isNormal _).mpr ⟨_, rfl⟩
    have hml : pM ml = rational F (fam.M Q) m := by
      dsimp only [pM, ml]
      rw [← map_comp_apply_of_hom (fam.l Q), levi_comp_leviRetraction]
      rfl
    change pM x ∈ ΓM
    rw [hx', map_mul, hmu, hml, one_mul]
    refine (hΓM _ ⟨m, rfl⟩).mpr ?_
    have hu : map F (fam.U Q) G (fam.iU Q ≫ fam.p Q) (rational F (fam.U Q) u) ∈ Γ :=
      fam.rationalImage_radical_le_of_le hRQ ⟨u, rfl⟩
    have hmul :
        map F (fam.U Q) G (fam.iU Q ≫ fam.p Q) (rational F (fam.U Q) u) *
          map F (fam.M Q) G (fam.l Q ≫ fam.p Q) (rational F (fam.M Q) m) =
        map F (fam.P Q) G (fam.p Q) x := heq.symm
    rw [← inv_mul_cancel_left
      (map F (fam.U Q) G (fam.iU Q ≫ fam.p Q) (rational F (fam.U Q) u))
      (map F (fam.M Q) G (fam.l Q ≫ fam.p Q) (rational F (fam.M Q) m)), hmul]
    exact mul_mem (inv_mem hu) hx
  have hΔ : ∀ u : AdelicSubgroupPoints.adelicPoints F G NQ, u ∈ ΔQ ↔ u.val ∈ Γ := by
    intro u
    refine ⟨fun hu => fam.rationalImage_radical_le_of_le hRQ
      ((mem_rationalSubgroup_range_iff (fam.iU Q ≫ fam.p Q) u).mp hu), ?_⟩
    intro hu
    exact (mem_rationalRadical_iff (R := Q) fam u).mpr (hΓQ hu)
  simp only [InducedInnerProductIntegrable.map_comp_apply]
  exact integrable_integral_quotient_iff_levi (fam.p Q) (fam.iU Q) (fam.l Q) hU μM hKc hμM Γ
    (rationalImage_le_rationalSubgroup (fam.p R)) hΓp ΓM
    ((isDiscrete_rationalSubgroup F (fam.M Q)).mono hΓMr) hΓMr hLevi hproj ΔQ
    (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G NQ) hΔ
    (fam.isProbabilityMeasure_restrict_fundamentalDomain Q) f hfm hfΓ hfN

end Langlands.Global.StandardParabolicFamily
