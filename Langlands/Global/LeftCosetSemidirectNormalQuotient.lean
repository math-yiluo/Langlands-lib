import Langlands.Global.LeftCosetSemidirectIntegral
import Langlands.Global.LeftCosetSemidirectNormalizedIntegral
import Langlands.Global.EisensteinConstantTerm.UnfoldingAdelic

/-! # Integrals over the quotient by the normal part of a split lattice

Let `H = N ⋊ M` be a split topological semidirect product with a split lattice `Γ`, whose
normal part is `Γ ∩ N` and whose complement part is `ΓM`. Scale the Haar measure of `H` so that a
fundamental domain of `Γ` has mass one, and the Haar measure of `M` so that a fundamental domain
of `ΓM` has mass one (`latticeNormalizedHaar`). For a measurable function `f` on `H` that is
left invariant under all of `N`, the integral of `f` over the quotient of `H` by the normal part
`Γ ∩ N` alone equals the integral of `f` over the complement `M`. See the paired Markdown. -/

noncomputable section

universe u v w

open MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global.LeftCosetSpace.Semidirect

variable {N : Type u} {M : Type v} {H : Type w} [Group N] [Group M] [Group H]
  (i : N →* H) (j : M →* H) (p : H →* M)
  (hpj : ∀ m, p (j m) = m)
  (hker : ∀ h, p h = 1 → ∃ n, i n = h)
  (hpi : ∀ n, p (i n) = 1)
  [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace H]
  [IsTopologicalGroup N] [IsTopologicalGroup M] [IsTopologicalGroup H]
  [SecondCountableTopology N] [SecondCountableTopology M] [SecondCountableTopology H]
  [LocallyCompactSpace N] [LocallyCompactSpace M] [LocallyCompactSpace H]
  [MeasurableSpace N] [MeasurableSpace M] [MeasurableSpace H]
  [BorelSpace N] [BorelSpace M] [BorelSpace H]
  (hi : IsEmbedding i) (hj : Continuous j) (hp : Continuous p)

omit [IsTopologicalGroup M] [SecondCountableTopology H] [LocallyCompactSpace N]
  [LocallyCompactSpace M] [LocallyCompactSpace H] in
include hpj hker hpi in
/-- A fundamental domain of a lattice `ΓN` of `N`, times all of `M`, is a fundamental domain in
`H` for every subgroup `Λ` of `H` whose elements are exactly the images of `ΓN`. -/
theorem isFundamentalDomain_normalProduct (ΓN : Subgroup N) (hΓN : IsDiscrete (ΓN : Set N))
    (Λ : Subgroup H) (hΛ : ∀ h, h ∈ Λ ↔ ∃ n ∈ ΓN, i n = h) (μ : Measure H) :
    IsFundamentalDomain Λ
      (prodHomeomorph i j p hpj hker hpi hi hj hp '' (fundamentalDomain ΓN hΓN ×ˢ univ)) μ := by
  classical
  let Φ := prodHomeomorph i j p hpj hker hpi hi hj hp
  have hS : MeasurableSet (Φ '' (fundamentalDomain ΓN hΓN ×ˢ (univ : Set M))) := by
    rw [Φ.image_eq_preimage_symm]
    exact Φ.symm.continuous.measurable
      ((measurableSet_fundamentalDomain ΓN hΓN).prod MeasurableSet.univ)
  refine IsFundamentalDomain.mk' hS.nullMeasurableSet fun h => ?_
  obtain ⟨⟨n, m⟩, rfl⟩ := Φ.surjective h
  obtain ⟨γN, hγN, hγNu⟩ := fundamentalDomain_unique ΓN hΓN n
  have hγΛ : i γN ∈ Λ := (hΛ _).mpr ⟨γN, γN.property, rfl⟩
  let γ : Λ := ⟨i γN, hγΛ⟩
  have hmul : ∀ n' : N, i n' * Φ (n, m) = Φ (n' * n, m) := by
    intro n'
    simp only [Φ, prodHomeomorph_apply, map_mul, mul_assoc]
  refine ⟨γ, ?_, ?_⟩
  · change i γN * Φ (n, m) ∈ _
    rw [hmul]
    exact ⟨(γN * n, m), ⟨hγN, mem_univ _⟩, rfl⟩
  · intro δ hδ
    obtain ⟨δN, hδN, hδeq⟩ := (hΛ δ).mp δ.property
    have hδmem : (⟨δN, hδN⟩ : ΓN) = γN := by
      apply hγNu
      change δN * n ∈ fundamentalDomain ΓN hΓN
      have h' : (δ : H) * Φ (n, m) = Φ (δN * n, m) := by rw [← hδeq, hmul]
      obtain ⟨⟨n', m'⟩, ⟨hn', -⟩, hx⟩ := hδ
      have hx' : Φ (n', m') = Φ (δN * n, m) := by
        rw [hx]; exact h'
      have := congrArg Prod.fst (Φ.injective hx')
      simp only at this
      rwa [← this]
    apply Subtype.ext
    change (δ : H) = i γN
    rw [← hδeq, ← hδmem]

variable (Γ : Subgroup H) (hΓ : IsDiscrete (Γ : Set H))
  (ΓM : Subgroup M) (hΓM : IsDiscrete (ΓM : Set M))
  (hjΓ : ∀ m ∈ ΓM, j m ∈ Γ) (hpΓ : ∀ h ∈ Γ, p h ∈ ΓM)

omit [IsTopologicalGroup N] [SecondCountableTopology N] [LocallyCompactSpace N]
  [MeasurableSpace N] [BorelSpace N] in
/-- The normal-quotient integration identity for a discrete subgroup `Γ` of `H`, a discrete
subgroup `ΓM` of `M` and a discrete subgroup `Λ` of `H`: every measurable `f : H → ℂ` that is
left invariant under `i(N)` has the same integral at representatives over `Λ \ H`, for the
quotient of the Haar measure of `H` normalized by `Γ`, as `f ∘ j` over `M`, for the Haar measure
of `M` normalized by `ΓM`. -/
def NormalQuotientIntegralStatement (Λ : Subgroup H) (hΛ : IsDiscrete (Λ : Set H)) : Prop :=
  ∀ f : H → ℂ, Measurable f → (∀ n h, f (i n * h) = f h) →
    ∫ q, f (Quotient.out q) ∂discreteQuotientMeasure Λ hΛ (latticeNormalizedHaar Γ hΓ) =
      ∫ m, f (j m) ∂latticeNormalizedHaar ΓM hΓM

include hpj hker hpi hi hj hp hjΓ hpΓ in
/-- **Integration over the quotient by the normal part of a split lattice.** Let `Γ` be a lattice
of `H = N ⋊ M` that splits as `(Γ ∩ N) ⋊ ΓM`, with finite covolumes of `Γ ∩ N` in `N` and of
`ΓM` in `M`. Let `Λ = Γ ∩ ker p` be its normal part. For a measurable `f` on `H` left invariant
under `N`, the integral of `f` at representatives over `Λ \ H`, for the quotient of the Haar
measure of `H` normalized by `Γ`, is the integral of `f ∘ j` over `M` for the Haar measure of `M`
normalized by `ΓM`. -/
theorem integral_discreteQuotientMeasure_out_eq_integral_complement
    (hΓN : IsDiscrete ((Γ.comap i : Subgroup N) : Set N))
    [IsFiniteMeasure (haarQuotientMeasure (Γ.comap i) hΓN)]
    [IsFiniteMeasure (haarQuotientMeasure ΓM hΓM)]
    (Λ : Subgroup H) (hΛ : IsDiscrete (Λ : Set H)) (hΛΓ : ∀ h, h ∈ Λ ↔ h ∈ Γ ∧ p h = 1)
    (f : H → ℂ) (hf : Measurable f) (hfN : ∀ n h, f (i n * h) = f h) :
    ∫ q, f (Quotient.out q) ∂discreteQuotientMeasure Λ hΛ (latticeNormalizedHaar Γ hΓ) =
      ∫ m, f (j m) ∂latticeNormalizedHaar ΓM hΓM := by
  classical
  let ΓN := Γ.comap i
  let EN := fundamentalDomain ΓN hΓN
  let EM := fundamentalDomain ΓM hΓM
  let EH := fundamentalDomain Γ hΓ
  let Φ := prodHomeomorph i j p hpj hker hpi hi hj hp
  let ν := (Measure.haar : Measure N).prod (Measure.haar : Measure M)
  -- `Λ` consists of the images of the normal lattice.
  have hΛN : ∀ h, h ∈ Λ ↔ ∃ n ∈ ΓN, i n = h := by
    intro h
    rw [hΛΓ]
    constructor
    · rintro ⟨hΓh, hph⟩
      obtain ⟨n, rfl⟩ := hker h hph
      exact ⟨n, hΓh, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨hn, hpi n⟩
  have hfΛ : ∀ γ ∈ Λ, ∀ x, f (γ * x) = f x := by
    intro γ hγ x
    obtain ⟨n, -, rfl⟩ := (hΛN γ).mp hγ
    exact hfN n x
  -- Haar measure of `H` as a product.
  obtain ⟨c, hc⟩ := exists_haar_eq_smul_map_prod hpj hker hpi hi hj hp
    (mulEquivHaarChar_conj_eq_one_of_finiteCovolume
      i j p hpj hker hpi hi hj Γ ΓM hΓM hjΓ hΓN)
  have hEN := haar_fundamentalDomain_ne_top ΓN hΓN
  have hEM := haar_fundamentalDomain_ne_top ΓM hΓM
  have hdomain := isFundamentalDomain_product
    i j p hpj hker hpi hi hj hp Γ ΓM hΓM hjΓ hpΓ hΓN
  have : Countable Γ := countable_of_isDiscrete Γ hΓ
  have : Countable Λ := countable_of_isDiscrete Λ hΛ
  have hSprod : MeasurableSet (Φ '' (EN ×ˢ EM)) := by
    rw [Φ.image_eq_preimage_symm]
    exact Φ.symm.continuous.measurable
      ((measurableSet_fundamentalDomain ΓN hΓN).prod (measurableSet_fundamentalDomain ΓM hΓM))
  have hmass :
      (Measure.haar : Measure H) EH =
        (c : ℝ≥0∞) * (Measure.haar : Measure N) EN * (Measure.haar : Measure M) EM := by
    rw [(isFundamentalDomain Γ hΓ Measure.haar).measure_eq hdomain]
    rw [hc, Measure.smul_apply, Measure.map_apply Φ.continuous.measurable hSprod,
      Φ.preimage_image, Measure.prod_prod, ENNReal.smul_def, smul_eq_mul, mul_assoc]
  -- Reduce the quotient integral to the normal product domain.
  have hdomainΛ := isFundamentalDomain_normalProduct i j p hpj hker hpi hi hj hp ΓN hΓN Λ hΛN
    (Measure.haar : Measure H)
  have hIΛ :
      ∫ x in fundamentalDomain Λ hΛ, f x ∂(Measure.haar : Measure H) =
        ((c : ℝ) * ((Measure.haar : Measure N) EN).toReal) •
          ∫ m, f (j m) ∂(Measure.haar : Measure M) := by
    rw [(isFundamentalDomain Λ hΛ Measure.haar).setIntegral_eq hdomainΛ
      (fun γ x => hfΛ γ γ.property x)]
    rw [hc, Measure.restrict_smul, integral_smul_nnreal_measure]
    change c • (∫ h in Φ '' (EN ×ˢ univ), f h ∂ν.map Φ) = _
    rw [Φ.isClosedEmbedding.setIntegral_map, Φ.preimage_image, ← Measure.prod_restrict,
      Measure.restrict_univ]
    have hfun : (fun x : N × M => f (Φ x)) = fun x => f (j x.2) := by
      funext x
      simp only [Φ, prodHomeomorph_apply, hfN]
    have hsnd := integral_fun_snd (μ := (Measure.haar : Measure N).restrict EN)
      (ν := (Measure.haar : Measure M)) (fun m : M => f (j m))
    rw [hfun, hsnd, Measure.real, Measure.restrict_apply_univ, NNReal.smul_def, smul_smul]
  rw [integral_discreteQuotientMeasure_out Λ hΛ _ f hf hfΛ]
  unfold latticeNormalizedHaar
  rw [Measure.restrict_smul, integral_smul_measure, integral_smul_measure, hIΛ]
  change ((Measure.haar : Measure H) EH)⁻¹.toReal • _ =
    ((Measure.haar : Measure M) EM)⁻¹.toReal • _
  rw [hmass, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal]
  have hmassN : ((Measure.haar : Measure N) EN).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨haar_fundamentalDomain_ne_zero ΓN hΓN, hEN⟩
  have hmassM : ((Measure.haar : Measure M) EM).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨haar_fundamentalDomain_ne_zero ΓM hΓM, hEM⟩
  have hc0 : (c : ℝ) ≠ 0 := by
    intro hz
    have hEH := haar_fundamentalDomain_ne_zero Γ hΓ
    apply hEH
    change (Measure.haar : Measure H) EH = 0
    rw [hmass]
    have : (c : ℝ≥0∞) = 0 := by
      rw [← ENNReal.coe_zero]
      exact congrArg _ (NNReal.coe_eq_zero.mp hz)
    rw [this, zero_mul, zero_mul]
  rw [smul_smul]
  congr 1
  field_simp

include hpj hker hpi hi hj hp hjΓ hpΓ in
/-- The normal-quotient integration identity holds when `Λ` is the normal part `Γ ∩ ker p` of a
split lattice `Γ` whose normal lattice and complement lattice `ΓM` have finite covolume. -/
theorem normalQuotientIntegral
    (hΓN : IsDiscrete ((Γ.comap i : Subgroup N) : Set N))
    [IsFiniteMeasure (haarQuotientMeasure (Γ.comap i) hΓN)]
    [IsFiniteMeasure (haarQuotientMeasure ΓM hΓM)]
    (Λ : Subgroup H) (hΛ : IsDiscrete (Λ : Set H)) (hΛΓ : ∀ h, h ∈ Λ ↔ h ∈ Γ ∧ p h = 1) :
    NormalQuotientIntegralStatement i j Γ hΓ ΓM hΓM Λ hΛ :=
  fun f hf hfN => integral_discreteQuotientMeasure_out_eq_integral_complement i j p hpj hker hpi
    hi hj hp Γ hΓ ΓM hΓM hjΓ hpΓ hΓN Λ hΛ hΛΓ f hf hfN

end Langlands.Global.LeftCosetSpace.Semidirect
