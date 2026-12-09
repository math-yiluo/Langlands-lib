import Langlands.Representation.NormalizedIntertwining.Archimedean.SliceIntertwining
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviOrbitFunctional
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesCompactPicture

/-!
# Orbit functionals and integrals over the inversion radical

Fubini for Levi orbit functionals, domination of `K`-finite functions by finitely many
translates, and the joint integrability over the compact Levi and the inversion radical. See the
paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear MeasureTheory MeasureTheory.Measure BlockShape
open Langlands.Archimedean Langlands.HarmonicAnalysis
open scoped ENNReal NNReal Manifold ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F]

local instance glBorelOF {n : ℕ} : MeasurableSpace (Langlands.GeneralLinear n F) := borel _
local instance glBorelSpaceOF {n : ℕ} : BorelSpace (Langlands.GeneralLinear n F) := ⟨rfl⟩
local instance unitaryBorelOF {n : ℕ} : MeasurableSpace (unitaryCompact F n) := borel _
local instance unitaryBorelSpaceOF {n : ℕ} : BorelSpace (unitaryCompact F n) := ⟨rfl⟩
local instance unitaryCompactSpaceOF {n : ℕ} : CompactSpace (unitaryCompact F n) :=
  compactSpace_unitaryCompact_rclike n

/-! ### Exchanging orbit functionals with integrals -/

section Fubini

variable {N : ℕ} {B : BlockShape N} (μK : ∀ i, Measure (unitaryCompact F (B.size i)))
  [∀ i, SigmaFinite (μK i)] {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]

/-- The integrand of the Levi orbit functional of `θ` at the point `y`, for a family `Φ` of
functions on the block Levi, as a function on `∏ K_i × X`. -/
def orbitIntegrand (θ : LeviOrbitFamily F B) (y : B.Levi F) (Φ : X → B.Levi F → ℂ) :
    (∀ i, unitaryCompact F (B.size i)) × X → ℂ :=
  fun p => (∏ i, θ i (y i) (p.1 i)) * Φ p.2 (fun i => y i *
    ((p.1 i : unitaryCompact F (B.size i)) : Langlands.GeneralLinear (B.size i) F))

theorem integrable_leviOrbitFunctional (θ : LeviOrbitFamily F B) (Φ : X → B.Levi F → ℂ)
    (hint : ∀ y, Integrable (orbitIntegrand θ y Φ) ((Measure.pi μK).prod ν)) :
    Integrable (fun x => leviOrbitFunctional μK θ (Φ x)) ν := by
  simp only [leviOrbitFunctional]
  exact integrable_finsetSum _ fun y _ => (hint y).integral_prod_right

/-- **Fubini for Levi orbit functionals.** -/
theorem leviOrbitFunctional_integral (θ : LeviOrbitFamily F B) (Φ : X → B.Levi F → ℂ)
    (hint : ∀ y, Integrable (orbitIntegrand θ y Φ) ((Measure.pi μK).prod ν)) :
    leviOrbitFunctional μK θ (fun m => ∫ x, Φ x m ∂ν) =
      ∫ x, leviOrbitFunctional μK θ (Φ x) ∂ν := by
  calc leviOrbitFunctional μK θ (fun m => ∫ x, Φ x m ∂ν)
      = ∑ y ∈ Fintype.piFinset (fun i => (θ i).support),
          ∫ k, ∫ x, orbitIntegrand θ y Φ (k, x) ∂ν ∂(Measure.pi μK) := by
        unfold leviOrbitFunctional
        refine Finset.sum_congr rfl fun y _ =>
          integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        exact (integral_const_mul _ _).symm
    _ = ∑ y ∈ Fintype.piFinset (fun i => (θ i).support),
          ∫ x, ∫ k, orbitIntegrand θ y Φ (k, x) ∂(Measure.pi μK) ∂ν :=
        Finset.sum_congr rfl fun y _ => integral_integral_swap (hint y)
    _ = ∫ x, leviOrbitFunctional μK θ (Φ x) ∂ν :=
        (integral_finsetSum _ fun y _ => (hint y).integral_prod_right).symm

/-- **Fubini for tensor data.** -/
theorem TensorDatum.eval_integral {π : Blocks F B} {h : ∀ i, InvariantPositiveForm (π i).gkRep}
    (D : TensorDatum μK h) (Φ : X → B.Levi F → ℂ)
    (hint : ∀ a y, Integrable (orbitIntegrand (D.term a).data y Φ) ((Measure.pi μK).prod ν)) :
    D.eval (fun m => ∫ x, Φ x m ∂ν) = ∫ x, D.eval (Φ x) ∂ν := by
  simp only [TensorDatum.eval]
  rw [integral_finsetSum _ fun a _ =>
    (integrable_leviOrbitFunctional μK ν _ Φ (hint a)).const_mul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, leviOrbitFunctional_integral μK ν _ Φ (hint a)]

end Fubini

/-! ### Domination by finitely many translates -/

section Domination

variable {n : ℕ}

/-- The span of the right translates of `φ` by the elements of `K`. -/
abbrev compactSpan (φ : Langlands.GeneralLinear n F → ℂ) :
    Submodule ℂ (Langlands.GeneralLinear n F → ℂ) :=
  Submodule.span ℂ (Set.range fun k : unitaryCompact F n =>
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) (k : Langlands.GeneralLinear n F) φ)

/-- **Domination of `K`-translates.** If the right `K`-translates of a continuous `φ` span a
finite-dimensional space, then `‖φ(z k)‖ ≤ C ∑_g ‖ψ_g(z)‖` for all `z` and `k ∈ K`, for finitely
many functions `ψ_g` of that span. -/
theorem exists_kFinite_domination {φ : Langlands.GeneralLinear n F → ℂ} (hφ : Continuous φ)
    [FiniteDimensional ℂ (compactSpan φ)] :
    ∃ (ι : Type) (_ : Fintype ι) (ψ : ι → Langlands.GeneralLinear n F → ℂ) (C : ℝ),
      (∀ g, ψ g ∈ compactSpan φ) ∧
        ∀ z, ∀ k ∈ unitaryCompact F n, ‖φ (z * k)‖ ≤ C * ∑ g, ‖ψ g z‖ := by
  obtain ⟨ι, hι, x, ψ, hψ, hexp⟩ := RealLeviProducts.exists_interp (compactSpan φ)
  have hb : ∀ g, ∃ C, ∀ k : unitaryCompact F n,
      ‖φ (x g * (k : Langlands.GeneralLinear n F))‖ ≤ C := fun g => by
    obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set (unitaryCompact F n))).exists_bound_of_continuousOn
      (f := fun k : unitaryCompact F n => φ (x g * (k : Langlands.GeneralLinear n F)))
      ((hφ.comp (continuous_const.mul continuous_subtype_val)).continuousOn)
    exact ⟨C, fun k => hC k (Set.mem_univ _)⟩
  choose Cg hCg using hb
  refine ⟨ι, hι, ψ, ∑ g, |Cg g|, hψ, fun z k hk => ?_⟩
  have hmem : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) k φ ∈ compactSpan φ :=
    Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
  have h := congrFun (hexp _ hmem) z
  change φ (z * k) = (∑ g, φ (x g * k) • ψ g) z at h
  rw [h, Finset.sum_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  gcongr
  exact (hCg g ⟨k, hk⟩).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun g => |Cg g|) (fun _ _ => abs_nonneg _) (Finset.mem_univ g)))

/-- Integrability of `x ↦ ψ(P(x) h)` for all `ψ` in the span of the `K`-translates of `φ`. -/
theorem integrable_of_mem_compactSpan {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {P : X → Langlands.GeneralLinear n F} {φ : Langlands.GeneralLinear n F → ℂ}
    (hI : ∀ h, Integrable (fun x => φ (P x * h)) ν) {ψ : Langlands.GeneralLinear n F → ℂ}
    (hψ : ψ ∈ compactSpan φ) : ∀ h, Integrable (fun x => ψ (P x * h)) ν := by
  induction hψ using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨k, rfl⟩ := hψ
    intro h
    change Integrable (fun x => φ (P x * h * (k : Langlands.GeneralLinear n F))) ν
    simpa only [mul_assoc] using hI (h * k)
  | zero => exact fun h => integrable_zero _ _ _
  | add ψ₁ ψ₂ _ _ h₁ h₂ => exact fun h => (h₁ h).add (h₂ h)
  | smul c ψ _ hψ => exact fun h => (hψ h).const_mul c

end Domination

/-! ### Joint integrability over the compact Levi and the inversion radical -/

section Joint

theorem blockNorm_eq_one_of_mem {n : ℕ} (A : BlockShape n) (ℓ : A.Levi F) (i : Fin A.length)
    (h : ℓ i ∈ unitaryCompact F (A.size i)) : blockNorm A ℓ i = 1 := by
  have hU : ((ℓ i : Langlands.GeneralLinear (A.size i) F) :
      Matrix (Fin (A.size i)) (Fin (A.size i)) F) ∈ Matrix.unitaryGroup (Fin (A.size i)) F := h
  have hd := Matrix.det_of_mem_unitary hU
  have hn : ‖((ℓ i : Langlands.GeneralLinear (A.size i) F) :
      Matrix (Fin (A.size i)) (Fin (A.size i)) F).det‖ = 1 := CStarRing.norm_of_mem_unitary hd
  unfold blockNorm
  rw [hn, one_pow]

theorem forwardScale_eq_one {n : ℕ} (A : BlockShape n) (τ : Equiv.Perm (Fin A.length))
    (ℓ : A.Levi F) (hℓ : ∀ i, ℓ i ∈ unitaryCompact F (A.size i)) : forwardScale A τ ℓ = 1 := by
  have h := coe_forwardScale A τ ℓ
  simp only [blockNorm_eq_one_of_mem A ℓ _ (hℓ _), Real.one_rpow, Finset.prod_const_one] at h
  exact_mod_cast h

variable [MeasurableSpace F] [BorelSpace F]

/-- The lower-integral form of `integral_inversionRadical_levi`, for `‖φ‖ₑ`. -/
theorem lintegral_inversionRadical_levi {n : ℕ} (A : BlockShape n)
    (τ : Equiv.Perm (Fin A.length)) (μ : Measure F) [μ.IsAddHaarMeasure] (m : A.Levi F)
    {φ : Langlands.GeneralLinear n F → ℂ} (hφ : Continuous φ) (h : Langlands.GeneralLinear n F) :
    ∫⁻ x, ‖φ ((weylRepresentative F A τ)⁻¹ * inversionRadical F A τ x *
        (permutedShape A τ).leviEmbedding F (permutedLevi A τ m) * h)‖ₑ
        ∂(Measure.pi fun _ => μ) =
      (forwardScale A τ m : ℝ≥0∞) * ∫⁻ x, ‖φ (A.leviEmbedding F m *
        ((weylRepresentative F A τ)⁻¹ * inversionRadical F A τ x * h))‖ₑ
        ∂(Measure.pi fun _ => μ) := by
  have hconj : (permutedShape A τ).leviEmbedding F (permutedLevi A τ m) =
      weylRepresentative F A τ * A.leviEmbedding F m * (weylRepresentative F A τ)⁻¹ :=
    (weylRepresentative_conj_permutedLevi A τ m).symm
  have hmeas : Measurable fun z : Langlands.GeneralLinear n F =>
      ‖φ (A.leviEmbedding F m * z * ((weylRepresentative F A τ)⁻¹ * h))‖ₑ :=
    (continuous_enorm.comp (hφ.comp
      ((continuous_const.mul continuous_id).mul continuous_const))).measurable
  have key := lintegral_forward_conj A τ μ m _ hmeas
  have e1 : ∀ y, A.leviEmbedding F m * ((A.leviEmbedding F m)⁻¹ * forwardRadicalPoint A τ y *
      A.leviEmbedding F m) * ((weylRepresentative F A τ)⁻¹ * h) =
      (weylRepresentative F A τ)⁻¹ * inversionRadical F A τ y *
        (permutedShape A τ).leviEmbedding F (permutedLevi A τ m) * h := fun y => by
    rw [hconj, forwardRadicalPoint_eq_inversionRadical]
    group
  have e2 : ∀ y, A.leviEmbedding F m * forwardRadicalPoint A τ y *
      ((weylRepresentative F A τ)⁻¹ * h) =
      A.leviEmbedding F m * ((weylRepresentative F A τ)⁻¹ * inversionRadical F A τ y * h) :=
    fun y => by
      rw [forwardRadicalPoint_eq_inversionRadical]
      group
  simp only [e1, e2] at key
  exact key

/-- **Joint integrability over the compact Levi and the inversion radical.** Let `φ` be
continuous, with finite-dimensional span of right `K`-translates, such that
`x ↦ φ(w⁻¹ n(x) h)` is integrable for every `h`. For a finite measure `ρ` on a second countable
space `Z`, a bounded continuous `c` and a continuous family `ℓ` of compact Levi elements, the
function `(z, x) ↦ c(z) φ(ι(a ℓ(z)) w⁻¹ n(x) k)` is integrable for `ρ` times the product Haar
measure, for every `a` in the Levi and `k ∈ K`. -/
theorem integrable_levi_inversion {n : ℕ} (A : BlockShape n) (τ : Equiv.Perm (Fin A.length))
    (μ : Measure F) [μ.IsAddHaarMeasure] {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] [SecondCountableTopology Z] (ρ : Measure Z) [IsFiniteMeasure ρ]
    {c : Z → ℂ} (hc : Continuous c) {Cc : ℝ} (hCc : ∀ z, ‖c z‖ ≤ Cc)
    {ℓ : Z → A.Levi F} (hℓ : Continuous ℓ) (hℓK : ∀ z i, ℓ z i ∈ unitaryCompact F (A.size i))
    (a : A.Levi F) {k : Langlands.GeneralLinear n F} (hk : k ∈ unitaryCompact F n)
    {φ : Langlands.GeneralLinear n F → ℂ} (hφ : Continuous φ) [FiniteDimensional ℂ (compactSpan φ)]
    (hI : ∀ h, Integrable (fun x => φ ((weylRepresentative F A τ)⁻¹ * inversionRadical F A τ x * h))
      (Measure.pi fun _ => μ)) :
    Integrable (fun p : Z × (InversionCoordinates A τ → F) => c p.1 *
        φ (A.leviEmbedding F (a * ℓ p.1) *
          ((weylRepresentative F A τ)⁻¹ * inversionRadical F A τ p.2 * k)))
      (ρ.prod (Measure.pi fun _ => μ)) := by
  have hcont : Continuous (fun p : Z × (InversionCoordinates A τ → F) => c p.1 *
      φ (A.leviEmbedding F (a * ℓ p.1) *
        ((weylRepresentative F A τ)⁻¹ * inversionRadical F A τ p.2 * k))) :=
    (hc.comp continuous_fst).mul (hφ.comp
      (((A.leviEmbeddingContinuous F).continuous.comp
        (continuous_const.mul (hℓ.comp continuous_fst))).mul
      ((continuous_const.mul ((continuous_inversionRadical A τ).comp continuous_snd)).mul
        continuous_const)))
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  obtain ⟨ι, hι, ψ, C, hψ, hdom⟩ := exists_kFinite_domination hφ
  have hψI : ∀ g, Integrable (fun x => ψ g ((weylRepresentative F A τ)⁻¹ *
      inversionRadical F A τ x * (permutedShape A τ).leviEmbedding F (permutedLevi A τ a)))
      (Measure.pi fun _ => μ) := fun g =>
    integrable_of_mem_compactSpan
      (P := fun x => (weylRepresentative F A τ)⁻¹ * inversionRadical F A τ x) hI (hψ g) _
  set M : ℝ≥0∞ := ∑ g, ∫⁻ x, ‖ψ g ((weylRepresentative F A τ)⁻¹ * inversionRadical F A τ x *
      (permutedShape A τ).leviEmbedding F (permutedLevi A τ a))‖ₑ ∂(Measure.pi fun _ => μ)
    with hMdef
  have hM : M < ⊤ := ENNReal.sum_lt_top.mpr fun g _ => (hψI g).2
  have hfs0 : (forwardScale A τ a : ℝ≥0∞) ≠ 0 := by
    have := forwardScale_pos A τ a
    exact_mod_cast this.ne'
  have hz : ∀ z, ∫⁻ x, ‖c z * φ (A.leviEmbedding F (a * ℓ z) *
      ((weylRepresentative F A τ)⁻¹ * inversionRadical F A τ x * k))‖ₑ ∂(Measure.pi fun _ => μ) ≤
      ENNReal.ofReal Cc * ((forwardScale A τ a : ℝ≥0∞)⁻¹ * (ENNReal.ofReal C * M)) := by
    intro z
    have hfs : (forwardScale A τ (a * ℓ z) : ℝ≥0∞) = forwardScale A τ a := by
      rw [forwardScale_mul, forwardScale_eq_one A τ (ℓ z) (hℓK z), mul_one]
    have htr := lintegral_inversionRadical_levi A τ μ (a * ℓ z) hφ k
    rw [hfs] at htr
    have hk' : (permutedShape A τ).leviEmbedding F (permutedLevi A τ (ℓ z)) * k ∈
        unitaryCompact F n :=
      mul_mem (PrincipalSeries.leviEmbedding_mem_unitaryCompact _ fun i => hℓK z _) hk
    have hbd : ∫⁻ x, ‖φ ((weylRepresentative F A τ)⁻¹ * inversionRadical F A τ x *
        (permutedShape A τ).leviEmbedding F (permutedLevi A τ (a * ℓ z)) * k)‖ₑ
        ∂(Measure.pi fun _ => μ) ≤ ENNReal.ofReal C * M := by
      calc _ ≤ ∫⁻ x, ENNReal.ofReal C * ∑ g, ‖ψ g ((weylRepresentative F A τ)⁻¹ *
            inversionRadical F A τ x *
              (permutedShape A τ).leviEmbedding F (permutedLevi A τ a))‖ₑ
            ∂(Measure.pi fun _ => μ) := by
            refine lintegral_mono fun x => ?_
            have e : (weylRepresentative F A τ)⁻¹ * inversionRadical F A τ x *
                (permutedShape A τ).leviEmbedding F (permutedLevi A τ (a * ℓ z)) * k =
                ((weylRepresentative F A τ)⁻¹ * inversionRadical F A τ x *
                  (permutedShape A τ).leviEmbedding F (permutedLevi A τ a)) *
                ((permutedShape A τ).leviEmbedding F (permutedLevi A τ (ℓ z)) * k) := by
              rw [permutedLevi_mul, map_mul]
              group
            rw [e, ← ofReal_norm]
            refine (ENNReal.ofReal_le_ofReal (hdom _ _ hk')).trans ?_
            rw [ENNReal.ofReal_mul' (Finset.sum_nonneg fun _ _ => norm_nonneg _),
              ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
            simp only [ofReal_norm, le_refl]
        _ = ENNReal.ofReal C * M := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_finsetSum' _ fun g _ => (hψI g).1.enorm]
    have hJ : ∫⁻ x, ‖φ (A.leviEmbedding F (a * ℓ z) *
        ((weylRepresentative F A τ)⁻¹ * inversionRadical F A τ x * k))‖ₑ
        ∂(Measure.pi fun _ => μ) ≤ (forwardScale A τ a : ℝ≥0∞)⁻¹ * (ENNReal.ofReal C * M) := by
      rw [htr] at hbd
      calc _ = (forwardScale A τ a : ℝ≥0∞)⁻¹ * ((forwardScale A τ a : ℝ≥0∞) *
            ∫⁻ x, ‖φ (A.leviEmbedding F (a * ℓ z) *
              ((weylRepresentative F A τ)⁻¹ * inversionRadical F A τ x * k))‖ₑ
            ∂(Measure.pi fun _ => μ)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hfs0 ENNReal.coe_ne_top, one_mul]
        _ ≤ _ := by gcongr
    simp only [enorm_mul]
    rw [lintegral_const_mul' _ _ enorm_ne_top]
    refine mul_le_mul' ?_ hJ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hCc z)
  show ∫⁻ p, ‖c p.1 * φ (A.leviEmbedding F (a * ℓ p.1) *
      ((weylRepresentative F A τ)⁻¹ * inversionRadical F A τ p.2 * k))‖ₑ
      ∂(ρ.prod (Measure.pi fun _ => μ)) < ⊤
  rw [lintegral_prod _ hcont.aestronglyMeasurable.enorm]
  calc _ ≤ ∫⁻ _, ENNReal.ofReal Cc * ((forwardScale A τ a : ℝ≥0∞)⁻¹ *
          (ENNReal.ofReal C * M)) ∂ρ := lintegral_mono hz
    _ = ENNReal.ofReal Cc * ((forwardScale A τ a : ℝ≥0∞)⁻¹ * (ENNReal.ofReal C * M)) *
          ρ Set.univ := lintegral_const _
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hfs0))
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM))) (measure_lt_top _ _)

end Joint

end Langlands.NormalizedIntertwining.Archimedean
