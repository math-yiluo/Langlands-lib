import Langlands.Global.AdelicAdjunctionIwasawaMeasure

/-! # Averaging over the adelic radical in an integral over `Γ \ G(𝔸)`

Let `P = M U` be a parabolic subgroup of `G`, `K` a compact subgroup of `G(𝔸)` and `μ_M` a Haar
measure of `M(𝔸)` compatible with the Haar measure of `G(𝔸)` for the Iwasawa decomposition. Let
`Γ ⊆ P(F)` be a discrete subgroup containing `M(F)`, and `Δ = Γ ∩ U(𝔸)`. For a function `f` on
`Γ \ G(𝔸)` that is left invariant under `U(𝔸)` and a function `ψ` on `Γ \ G(𝔸)`, the integral of
`f · conj ψ` over `Γ \ G(𝔸)` does not change when `ψ` is replaced by its average
`ψ_U(x) = ∫_{Δ \ U(𝔸)} ψ(u x) du` over the radical
(`ParabolicIwasawaMeasure.integrable_and_integral_mul_conj_radicalAverage`).

For `Γ = P(F)` and the normalized Haar measure on `U(F) \ U(𝔸)` the average is the constant term
`ψ_P`; this is the familiar identity `∫_{P(F) \ G(𝔸)} f · conj ψ = ∫_{P(F) \ G(𝔸)} f · conj ψ_P`
for functions `f` on `U(𝔸) P(F) \ G(𝔸)`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Set
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme EisensteinConstantTerm

namespace ParabolicIwasawaMeasure

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffine U.X.left]
  (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P)
  [IsClosedImmersion (iU ≫ p).hom.hom.left] (l : M ⟶ P)

local notation "N" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iU ≫ p))
local notation "iG" => (ContinuousMonoidHom.toMonoidHom (map F P G p))
local notation "inclM" => (ContinuousMonoidHom.toMonoidHom (map F M P l))
local notation "Gₐ" => AdelicGroupPoints F G
local notation "Mₐ" => AdelicGroupPoints F M

variable [IsIso (subgroupMultiplication l iU)]
  (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)

variable (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure]

local notation "S" => (SubgroupFunctor.range (iU ≫ p))

variable [hN : IsClosed (AdelicSubgroupPoints.adelicPoints F G
  (SubgroupFunctor.range (iU ≫ p)) : Set (AdelicGroupPoints F G))]

local instance : LocallyCompactSpace N := hN.locallyCompactSpace
local instance : PolishSpace N := hN.polishSpace
local notation "μN" => (AdelicSubgroupPoints.normalizedHaarMeasure F G S)

variable {K : Subgroup (AdelicGroupPoints F G)}
  (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))

local notation "μK" => (compactHaarProbability F G K hKc)

include hU in
set_option maxHeartbeats 1600000 in
/-- **Replacing a factor by its average over the adelic radical.** Let `μ_M` be compatible with
the Haar measure of `G(𝔸)` for the Iwasawa decomposition, `Γ ⊆ P(F)` a subgroup of `G(F)`
containing `M(F)`, `Δ = Γ ∩ N` with `N = U(𝔸)`, and suppose that the chosen fundamental domain
`D_N` of `Δ` in `N` has mass one. Let `f`, `ψ`, `ψ_U` be measurable functions on `G(𝔸)`, left
invariant under `Γ`, with `f` and `ψ_U` left invariant under `N` and
`ψ_U(x) = ∫_{D_N} ψ(u x) du`. If `f · conj ψ` is integrable on `Γ \ G(𝔸)` for the quotient of the
Haar measure, then so is `f · conj ψ_U`, and the two integrals are equal. -/
theorem integrable_and_integral_mul_conj_radicalAverage
    (hμM : IsIwasawaCompatibleMeasure K hKc p iU l μM)
    (Γ : Subgroup Gₐ) (hΓr : Γ ≤ rationalSubgroup F G) (hΓp : Γ ≤ MonoidHom.range iG)
    (hLevi : ∀ m ∈ rationalSubgroup F M, iG (inclM m) ∈ Γ)
    (Δ : Subgroup N) (hΔ : ∀ u : N, u ∈ Δ ↔ u.val ∈ Γ) (hΔd : IsDiscrete (Δ : Set N))
    (hprob : IsProbabilityMeasure (Measure.restrict μN (LeftCosetSpace.fundamentalDomain Δ hΔd)))
    {f ψ ψU : Gₐ → ℂ} (hfm : Measurable f) (hψm : Measurable ψ) (hψUm : Measurable ψU)
    (hfΓ : ∀ d ∈ Γ, ∀ g, f (d * g) = f g) (hψΓ : ∀ d ∈ Γ, ∀ g, ψ (d * g) = ψ g)
    (hψUΓ : ∀ d ∈ Γ, ∀ g, ψU (d * g) = ψU g)
    (hfN : ∀ (u : N) (g : Gₐ), f (u.val * g) = f g)
    (hψUN : ∀ (u : N) (g : Gₐ), ψU (u.val * g) = ψU g)
    (hψU : ∀ x : Gₐ, ψU x = ∫ u, ψ (u.val * x)
      ∂(Measure.restrict μN (LeftCosetSpace.fundamentalDomain Δ hΔd)))
    (hint : Integrable (fun q : LeftCosetSpace Γ => f q.out * (starRingEnd ℂ) (ψ q.out))
      (LeftCosetSpace.discreteQuotientMeasure Γ ((isDiscrete_rationalSubgroup F G).mono hΓr)
        (Measure.haar : Measure Gₐ))) :
    Integrable (fun q : LeftCosetSpace Γ => f q.out * (starRingEnd ℂ) (ψU q.out))
        (LeftCosetSpace.discreteQuotientMeasure Γ ((isDiscrete_rationalSubgroup F G).mono hΓr)
          (Measure.haar : Measure Gₐ)) ∧
      ∫ q : LeftCosetSpace Γ, f q.out * (starRingEnd ℂ) (ψU q.out)
          ∂(LeftCosetSpace.discreteQuotientMeasure Γ ((isDiscrete_rationalSubgroup F G).mono hΓr)
            (Measure.haar : Measure Gₐ)) =
        ∫ q : LeftCosetSpace Γ, f q.out * (starRingEnd ℂ) (ψ q.out)
          ∂(LeftCosetSpace.discreteQuotientMeasure Γ ((isDiscrete_rationalSubgroup F G).mono hΓr)
            (Measure.haar : Measure Gₐ)) := by
  have hΓ := (isDiscrete_rationalSubgroup F G).mono hΓr
  let Dn := LeftCosetSpace.fundamentalDomain Δ hΔd
  let Dm := LeftCosetSpace.fundamentalDomain (rationalSubgroup F M) (isDiscrete_rationalSubgroup F M)
  let dμ := Measure.withDensity μM (fun m => ENNReal.ofReal (inverseModulus l m))
  let μn := Measure.restrict μN Dn
  let ρ := Measure.prod (Measure.restrict dμ Dm) μK
  let ν := (Measure.prod μn (Measure.restrict dμ Dm)).prod μK
  have : IsProbabilityMeasure μn := hprob
  let : SFinite (Measure.restrict dμ Dm) := inferInstanceAs (SFinite (Measure.restrict
    (Measure.withDensity μM _) Dm))
  let T : (N × Mₐ) × K → Gₐ := fun z => z.1.1.val * iG (inclM z.1.2) * z.2.val
  have hT : Continuous T :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
      ((map F P G p).continuous.comp ((map F M P l).continuous.comp
        (continuous_snd.comp continuous_fst)))).mul (continuous_subtype_val.comp continuous_snd)
  have hQ : LeftCosetSpace.discreteQuotientMeasure Γ hΓ (Measure.haar : Measure Gₐ) =
      Measure.map (LeftCosetSpace.mk Γ ∘ T) ν := by
    have h := map_iwasawaDiscreteProduct p iU l hU μM hKc hμM Γ hΓr hΓp hLevi Δ hΔ
    exact h
  have hΦm : Measurable (LeftCosetSpace.mk Γ ∘ T) :=
    (LeftCosetSpace.measurable_mk Γ).comp hT.measurable
  -- the two integrands on the quotient
  let B₁ : LeftCosetSpace Γ → ℂ := fun q => f q.out * (starRingEnd ℂ) (ψ q.out)
  let B₂ : LeftCosetSpace Γ → ℂ := fun q => f q.out * (starRingEnd ℂ) (ψU q.out)
  have hinv₁ : ∀ d ∈ Γ, ∀ g, f (d * g) * (starRingEnd ℂ) (ψ (d * g)) =
      f g * (starRingEnd ℂ) (ψ g) := fun d hd g => by rw [hfΓ d hd, hψΓ d hd]
  have hinv₂ : ∀ d ∈ Γ, ∀ g, f (d * g) * (starRingEnd ℂ) (ψU (d * g)) =
      f g * (starRingEnd ℂ) (ψU g) := fun d hd g => by rw [hfΓ d hd, hψUΓ d hd]
  have hB₁m : Measurable B₁ := LeftCosetSpace.measurable_out_of_invariant Γ
    (hfm.mul (Complex.continuous_conj.measurable.comp hψm)) hinv₁
  have hB₂m : Measurable B₂ := LeftCosetSpace.measurable_out_of_invariant Γ
    (hfm.mul (Complex.continuous_conj.measurable.comp hψUm)) hinv₂
  have hB₁T : ∀ z, B₁ ((LeftCosetSpace.mk Γ ∘ T) z) =
      f (iG (inclM z.1.2) * z.2.val) *
        (starRingEnd ℂ) (ψ (z.1.1.val * (iG (inclM z.1.2) * z.2.val))) := by
    intro z
    change f (LeftCosetSpace.mk Γ (T z)).out * (starRingEnd ℂ) (ψ (LeftCosetSpace.mk Γ (T z)).out) = _
    rw [LeftCosetSpace.out_mk_of_invariant Γ (fun g => f g * (starRingEnd ℂ) (ψ g)) hinv₁]
    simp only [T, mul_assoc, hfN]
  have hB₂T : ∀ z, B₂ ((LeftCosetSpace.mk Γ ∘ T) z) =
      f (iG (inclM z.1.2) * z.2.val) * (starRingEnd ℂ) (ψU (iG (inclM z.1.2) * z.2.val)) := by
    intro z
    change f (LeftCosetSpace.mk Γ (T z)).out *
      (starRingEnd ℂ) (ψU (LeftCosetSpace.mk Γ (T z)).out) = _
    rw [LeftCosetSpace.out_mk_of_invariant Γ (fun g => f g * (starRingEnd ℂ) (ψU g)) hinv₂]
    simp only [T, mul_assoc, hfN, hψUN]
  -- reassociate the coordinates `((u, m), k) ↦ (u, (m, k))`
  let e : (N × Mₐ) × K ≃ᵐ N × (Mₐ × K) := MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e ν (μn.prod ρ) :=
    measurePreserving_prodAssoc μn (Measure.restrict dμ Dm) μK
  let y : Mₐ × K → Gₐ := fun w => iG (inclM w.1) * w.2.val
  have hy : Continuous y := ((map F P G p).continuous.comp ((map F M P l).continuous.comp
    continuous_fst)).mul (continuous_subtype_val.comp continuous_snd)
  let g₁ : N × (Mₐ × K) → ℂ := fun w =>
    f (y w.2) * (starRingEnd ℂ) (ψ (w.1.val * y w.2))
  let h₂ : Mₐ × K → ℂ := fun w => f (y w) * (starRingEnd ℂ) (ψU (y w))
  have hg₁e : ∀ z, g₁ (e z) = B₁ ((LeftCosetSpace.mk Γ ∘ T) z) := fun z => (hB₁T z).symm
  have hh₂e : ∀ z, h₂ (e z).2 = B₂ ((LeftCosetSpace.mk Γ ∘ T) z) := fun z => (hB₂T z).symm
  have hg₁m : Measurable g₁ :=
    (hfm.comp (hy.measurable.comp measurable_snd)).mul (Complex.continuous_conj.measurable.comp
      (hψm.comp ((continuous_subtype_val.comp continuous_fst).mul
        (hy.comp continuous_snd)).measurable))
  have hh₂m : Measurable h₂ :=
    (hfm.comp hy.measurable).mul (Complex.continuous_conj.measurable.comp (hψUm.comp hy.measurable))
  -- integrability of `g₁` on `μn × ρ`
  have hB₁int : Integrable (B₁ ∘ (LeftCosetSpace.mk Γ ∘ T)) ν := by
    rw [hQ] at hint
    exact (integrable_map_measure hB₁m.aestronglyMeasurable hΦm.aemeasurable).mp hint
  have hg₁int : Integrable g₁ (μn.prod ρ) := by
    rw [← he.integrable_comp_emb e.measurableEmbedding]
    exact hB₁int.congr (Filter.Eventually.of_forall fun z => (hg₁e z).symm)
  -- the average over the radical
  have havg : ∀ w : Mₐ × K, ∫ u, g₁ (u, w) ∂μn = h₂ w := by
    intro w
    simp only [g₁, h₂]
    rw [integral_const_mul, integral_conj, ← hψU (y w)]
  -- integrability of `h₂` on `ρ`
  have hh₂int : Integrable h₂ ρ := by
    refine Integrable.mono' hg₁int.integral_norm_prod_right hh₂m.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [← havg w]
    exact norm_integral_le_integral_norm _
  have hg₂int : Integrable (fun w : N × (Mₐ × K) => h₂ w.2) (μn.prod ρ) := by
    have h1 : Integrable (fun _ : N => (1 : ℂ)) μn := integrable_const 1
    simpa only [one_mul] using h1.mul_prod hh₂int
  have hB₂int : Integrable (B₂ ∘ (LeftCosetSpace.mk Γ ∘ T)) ν := by
    rw [← he.integrable_comp_emb e.measurableEmbedding] at hg₂int
    exact hg₂int.congr (Filter.Eventually.of_forall fun z => hh₂e z)
  refine ⟨?_, ?_⟩
  · rw [hQ]
    exact (integrable_map_measure hB₂m.aestronglyMeasurable hΦm.aemeasurable).mpr hB₂int
  · rw [hQ, integral_map hΦm.aemeasurable hB₂m.aestronglyMeasurable,
      integral_map hΦm.aemeasurable hB₁m.aestronglyMeasurable]
    have e₁ : ∫ z, B₁ ((LeftCosetSpace.mk Γ ∘ T) z) ∂ν = ∫ w, g₁ w ∂(μn.prod ρ) := by
      rw [← he.integral_comp' g₁]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hg₁e z).symm)
    have e₂ : ∫ z, B₂ ((LeftCosetSpace.mk Γ ∘ T) z) ∂ν = ∫ w, h₂ w.2 ∂(μn.prod ρ) := by
      rw [← he.integral_comp' (fun w : N × (Mₐ × K) => h₂ w.2)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hh₂e z).symm)
    rw [e₁, e₂, integral_prod_symm _ hg₁int, integral_prod_symm _ hg₂int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [integral_const, probReal_univ, one_smul]
    exact (havg w).symm

end ParabolicIwasawaMeasure

end Langlands.Global.AdelicGroupPoints
