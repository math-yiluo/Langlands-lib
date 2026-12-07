import Langlands.BaseChange.NormalizedParabolicConstantTerm
import Langlands.BaseChange.TwistedVanDijk.Measures
import Langlands.HarmonicAnalysis.Distribution.Basic

/-!
# Constant terms of functions invariant under conjugation by an open subgroup of `K`

Let `E` be a nonarchimedean local field, `K = GL_n(𝒪_E)`, `P = L U` a standard block
parabolic subgroup and `J ≤ K` an open subgroup. For a Schwartz–Bruhat function `φ` on
`GL_n(E)` invariant under conjugation by `J`, the normalized constant term of `φ` along `P`
is `mes(J)` times a finite sum over `K / J` of un-averaged constant terms
`ℓ ↦ δ_P(ℓ)^{1/2} ∫_U φ(k⁻¹ ℓ u k) du`. The summand of `k` depends, up to conjugation by
`L ∩ K`, only on the double coset `(K ∩ P) k J`. Hence a linear form on the Levi invariant
under conjugation by `L ∩ K` takes the same value on the constant term as on the sum of the
summands at double-coset representatives. This is the first step, formula (1), of the proof of
Waldspurger's lemma IV 3. See the paired Markdown.
-/

noncomputable section

open MeasureTheory Topology Set

namespace Langlands.BaseChange

open Langlands.HarmonicAnalysis Langlands.GeneralLinear ParabolicConstantTerm

namespace ParahoricCosetConstantTerm

universe uE

variable (E : Type uE) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ} (B : BlockShape n)

/-- Conjugation of test functions: `conj a ψ` is `x ↦ ψ (a⁻¹ * x * a)`. -/
def conj (a : GeneralLinear n E) :
    SchwartzBruhat (GeneralLinear n E) ≃ₗ[ℂ] SchwartzBruhat (GeneralLinear n E) :=
  Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph a⁻¹)

@[simp] theorem conj_apply (a : GeneralLinear n E) (ψ : SchwartzBruhat (GeneralLinear n E))
    (x : GeneralLinear n E) : conj E a ψ x = ψ (a⁻¹ * x * a) := by
  simp [conj]

theorem conj_mul (a b : GeneralLinear n E) (ψ : SchwartzBruhat (GeneralLinear n E)) :
    conj E (a * b) ψ = conj E a (conj E b ψ) := by
  apply schwartzBruhat_ext
  intro x
  simp only [conj_apply, mul_inv_rev, mul_assoc]

/-- An open subgroup of `K = GL_n(𝒪_E)` has finite index in `K`. -/
theorem finite_quotient (J : Subgroup (GeneralLinear n E))
    (hJ : IsOpen (J : Set (GeneralLinear n E))) :
    Finite (standardMaximalCompact E n ⧸ J.subgroupOf (standardMaximalCompact E n)) := by
  have : CompactSpace (standardMaximalCompact E n) :=
    isCompact_iff_compactSpace.mp (isCompact_standardMaximalCompact E n)
  exact Subgroup.quotient_finite_of_isOpen _ (hJ.preimage continuous_subtype_val)

variable [MeasurableSpace (B.unipotentRadical E)] [BorelSpace (B.unipotentRadical E)]

/-- The un-averaged normalized constant term `ψ ↦ (ℓ ↦ δ_P(ℓ)^{1/2} ∫_U ψ(ℓ u) du)`, with the
Haar measure on `U` giving `U ∩ K` volume one. -/
def radicalConstantTerm :
    SchwartzBruhat (GeneralLinear n E) →ₗ[ℂ] SchwartzBruhat (B.Levi E) :=
  haveI := LocalFieldTopology.t2Space E
  mulLocallyConstant (isLocallyConstant_leviHalfModulus E B) ∘ₗ
    radicalIntegral B (standardRadicalHaar E B)

theorem radicalConstantTerm_apply (ψ : SchwartzBruhat (GeneralLinear n E)) (ℓ : B.Levi E) :
    radicalConstantTerm E B ψ ℓ =
      ((LocalFieldData.ofInstances E).leviHalfModulus B ℓ : ℂ) *
        ∫ u, ψ (B.leviEmbedding E ℓ * ((u : B.parabolic E) : GeneralLinear n E))
          ∂(standardRadicalHaar E B) := by
  simp only [radicalConstantTerm, LinearMap.coe_comp, Function.comp_apply,
    mulLocallyConstant_apply, radicalIntegral_apply]


/-- Right translation by an element of `U ∩ K` preserves the Haar measure on `U` giving
`U ∩ K` volume one. -/
theorem integral_mul_right_radical (F : B.unipotentRadical E → ℂ) (v : B.unipotentRadical E)
    (hv : ((v : B.parabolic E) : GeneralLinear n E) ∈ standardMaximalCompact E n) :
    ∫ u, F (u * v) ∂(standardRadicalHaar E B) = ∫ u, F u ∂(standardRadicalHaar E B) := by
  have hmap : (standardRadicalHaar E B).map (· * v) = standardRadicalHaar E B := by
    apply eq_standardRadicalHaar
    have hopen : IsOpen {u : B.unipotentRadical E |
        ((u : B.parabolic E) : GeneralLinear n E) ∈ standardMaximalCompact E n} :=
      (isOpen_standardMaximalCompact E n).preimage
        (continuous_subtype_val.comp continuous_subtype_val)
    rw [Measure.map_apply (continuous_mul_const v).measurable hopen.measurableSet]
    convert standardRadicalHaar_radicalCompact E B using 2
    ext u
    simp only [mem_preimage, mem_ofPred_eq, Subgroup.coe_mul]
    exact Subgroup.mul_mem_cancel_right _ hv
  have h := (Homeomorph.mulRight v).toMeasurableEquiv.measurableEmbedding.integral_map
    (μ := standardRadicalHaar E B) F
  rw [show (⇑(Homeomorph.mulRight v).toMeasurableEquiv : B.unipotentRadical E → _) = (· * v)
    from rfl, hmap] at h
  exact h.symm

/-- Conjugation by an element of `L ∩ K` preserves the Haar measure on `U` giving `U ∩ K`
volume one. -/
theorem integral_leviAction (F : B.unipotentRadical E → ℂ) (l : B.Levi E)
    (hl : B.leviEmbedding E l ∈ standardMaximalCompact E n) :
    ∫ u, F (B.leviAction E l u) ∂(standardRadicalHaar E B) =
      ∫ u, F u ∂(standardRadicalHaar E B) := by
  have hc : ∀ m : B.Levi E, Continuous (fun u : B.unipotentRadical E => B.leviAction E m u) := by
    intro m
    refine continuous_induced_rng.mpr ?_
    have h : Continuous (fun u : B.unipotentRadical E =>
        B.leviInParabolic E m * (u : B.parabolic E) * (B.leviInParabolic E m)⁻¹) :=
      (continuous_const.mul continuous_subtype_val).mul continuous_const
    convert h using 1
    funext u
    rw [Function.comp_apply, BlockShape.leviAction, MonoidHom.comp_apply,
      MulAut.conjNormal_apply]
  have hsymm : (B.leviAction E l).symm = B.leviAction E l⁻¹ := by
    rw [map_inv, MulAut.inv_def]
  let e : B.unipotentRadical E ≃ₜ B.unipotentRadical E :=
    { toEquiv := (B.leviAction E l).toEquiv
      continuous_toFun := hc l
      continuous_invFun := by
        change Continuous (B.leviAction E l).symm
        rw [hsymm]
        exact hc l⁻¹ }
  have : ((standardRadicalHaar E B).map (B.leviAction E l)).IsHaarMeasure := by
    refine (B.leviAction E l).isHaarMeasure_map _ (hc l) ?_
    rw [hsymm]
    exact hc l⁻¹
  have hmap : (standardRadicalHaar E B).map (B.leviAction E l) = standardRadicalHaar E B := by
    apply eq_standardRadicalHaar
    have hopen : IsOpen {u : B.unipotentRadical E |
        ((u : B.parabolic E) : GeneralLinear n E) ∈ standardMaximalCompact E n} :=
      (isOpen_standardMaximalCompact E n).preimage
        (continuous_subtype_val.comp continuous_subtype_val)
    rw [Measure.map_apply (hc l).measurable hopen.measurableSet]
    convert standardRadicalHaar_radicalCompact E B using 2
    ext u
    simp only [mem_preimage, mem_ofPred_eq]
    change B.leviEmbedding E l * ((u : B.parabolic E) : GeneralLinear n E) *
      (B.leviEmbedding E l)⁻¹ ∈ standardMaximalCompact E n ↔ _
    constructor
    · intro h
      have := mul_mem (mul_mem (inv_mem hl) h) hl
      simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using this
    · intro h
      exact mul_mem (mul_mem hl h) (inv_mem hl)
  have h := e.toMeasurableEquiv.measurableEmbedding.integral_map
    (μ := standardRadicalHaar E B) F
  rw [show (⇑e.toMeasurableEquiv : B.unipotentRadical E → _) = ⇑(B.leviAction E l)
    from rfl, hmap] at h
  exact h.symm

/-- **Conjugation by `(L ∩ K)(U ∩ K)`.** For `l ∈ L ∩ K` and `v ∈ U ∩ K`, the un-averaged
constant term of `x ↦ ψ((l v)⁻¹ x (l v))` is the un-averaged constant term of `ψ` composed with
conjugation `ℓ ↦ l⁻¹ ℓ l` on the Levi. -/
theorem radicalConstantTerm_conj (l : B.Levi E)
    (hl : B.leviEmbedding E l ∈ standardMaximalCompact E n) (v : B.unipotentRadical E)
    (hv : ((v : B.parabolic E) : GeneralLinear n E) ∈ standardMaximalCompact E n)
    (ψ : SchwartzBruhat (GeneralLinear n E)) :
    radicalConstantTerm E B
        (conj E (B.leviEmbedding E l * ((v : B.parabolic E) : GeneralLinear n E)) ψ) =
      Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l⁻¹)
        (radicalConstantTerm E B ψ) := by
  apply schwartzBruhat_ext
  intro ℓ
  simp only [radicalConstantTerm_apply, Hecke.TestFunction.pullback_apply,
    Distribution.conjugationHomeomorph_apply, conj_apply, inv_inv]
  set δ := (LocalFieldData.ofInstances E).leviHalfModulus B
  have hδ : δ (l⁻¹ * ℓ * l) = δ ℓ := by
    rw [map_mul, map_mul, map_inv, mul_comm _ (δ l), ← mul_assoc, mul_inv_cancel, one_mul]
  rw [hδ]
  congr 1
  set m : B.Levi E := l⁻¹ * ℓ * l with hm
  let W : B.unipotentRadical E := B.leviAction E m⁻¹ v⁻¹
  let F : B.unipotentRadical E → ℂ := fun y =>
    ψ (B.leviEmbedding E m * ((y : B.parabolic E) : GeneralLinear n E))
  have key : ∀ u : B.unipotentRadical E,
      ψ ((B.leviEmbedding E l * ((v : B.parabolic E) : GeneralLinear n E))⁻¹ *
          (B.leviEmbedding E ℓ * ((u : B.parabolic E) : GeneralLinear n E)) *
          (B.leviEmbedding E l * ((v : B.parabolic E) : GeneralLinear n E))) =
        F (W * B.leviAction E l⁻¹ u * v) := by
    intro u
    simp only [F, W]
    have h1 : (((B.leviAction E m⁻¹ v⁻¹ * B.leviAction E l⁻¹ u * v : B.unipotentRadical E) :
        B.parabolic E) : GeneralLinear n E) =
        B.leviEmbedding E m⁻¹ * ((v : B.parabolic E) : GeneralLinear n E)⁻¹ *
          (B.leviEmbedding E m⁻¹)⁻¹ *
          (B.leviEmbedding E l⁻¹ * ((u : B.parabolic E) : GeneralLinear n E) *
            (B.leviEmbedding E l⁻¹)⁻¹) * ((v : B.parabolic E) : GeneralLinear n E) := rfl
    rw [h1, hm]
    simp only [map_mul, map_inv]
    group
  calc ∫ u, ψ ((B.leviEmbedding E l * ((v : B.parabolic E) : GeneralLinear n E))⁻¹ *
          (B.leviEmbedding E ℓ * ((u : B.parabolic E) : GeneralLinear n E)) *
          (B.leviEmbedding E l * ((v : B.parabolic E) : GeneralLinear n E)))
          ∂(standardRadicalHaar E B)
      = ∫ u, F (W * B.leviAction E l⁻¹ u * v) ∂(standardRadicalHaar E B) :=
        integral_congr_ae (ae_of_all _ key)
    _ = ∫ u, F (W * u * v) ∂(standardRadicalHaar E B) :=
        integral_leviAction E B (fun y => F (W * y * v)) l⁻¹
          (by rw [map_inv]; exact inv_mem hl)
    _ = ∫ u, F (W * u) ∂(standardRadicalHaar E B) :=
        by simpa only [mul_assoc] using integral_mul_right_radical E B (fun y => F (W * y)) v hv
    _ = ∫ u, F u ∂(standardRadicalHaar E B) := integral_mul_left_eq_self F W

variable [MeasurableSpace (standardMaximalCompact E n)] [BorelSpace (standardMaximalCompact E n)]

/-- **Averaging over `K`.** If `J ≤ K` is open and `φ` is invariant under conjugation by `J`,
then `∫_K φ(k⁻¹ g k) dk = mes(J) ∑_{k ∈ K/J} φ(k⁻¹ g k)` for the Haar probability on `K`. -/
theorem integral_conj_eq_sum (J : Subgroup (GeneralLinear n E))
    (hJ : IsOpen (J : Set (GeneralLinear n E)))
    [Fintype (standardMaximalCompact E n ⧸ J.subgroupOf (standardMaximalCompact E n))]
    (φ : GeneralLinear n E → ℂ) (hφ : ∀ j ∈ J, ∀ x, φ (j⁻¹ * x * j) = φ x)
    (g : GeneralLinear n E) :
    ∫ k, φ ((k : GeneralLinear n E)⁻¹ * g * k) ∂(standardCompactHaar E n) =
      ((standardCompactHaar E n).real
          (J.subgroupOf (standardMaximalCompact E n) : Set (standardMaximalCompact E n)) : ℂ) *
        ∑ q : standardMaximalCompact E n ⧸ J.subgroupOf (standardMaximalCompact E n),
          φ (((Quotient.out q : standardMaximalCompact E n) : GeneralLinear n E)⁻¹ * g *
            (Quotient.out q : standardMaximalCompact E n)) := by
  have hmeas : MeasurableSet
      (J.subgroupOf (standardMaximalCompact E n) : Set (standardMaximalCompact E n)) :=
    (hJ.preimage continuous_subtype_val).measurableSet
  rw [TwistedVanDijk.integral_eq_sum_quotient_out (standardCompactHaar E n) _ hmeas
    (fun k : standardMaximalCompact E n => φ ((k : GeneralLinear n E)⁻¹ * g * k)), Finset.mul_sum]
  intro k j hj
  have hj' : (j : GeneralLinear n E) ∈ J := hj
  have := hφ j hj' ((k : GeneralLinear n E)⁻¹ * g * k)
  simpa only [Subgroup.coe_mul, mul_inv_rev, mul_assoc] using this

/-- **The constant term as a sum over `K / J`.** If `J ≤ K` is open and `φ` is invariant under
conjugation by `J`, the normalized constant term of `φ` is `mes(J)` times the sum over
`k ∈ K / J` of the un-averaged constant terms of `x ↦ φ(k⁻¹ x k)`. -/
theorem normalizedParabolicConstantTerm_eq_sum (J : Subgroup (GeneralLinear n E))
    (hJ : IsOpen (J : Set (GeneralLinear n E)))
    [Fintype (standardMaximalCompact E n ⧸ J.subgroupOf (standardMaximalCompact E n))]
    (φ : SchwartzBruhat (GeneralLinear n E)) (hφ : ∀ j ∈ J, ∀ x, φ (j⁻¹ * x * j) = φ x) :
    normalizedParabolicConstantTerm E B φ =
      ((standardCompactHaar E n).real
          (J.subgroupOf (standardMaximalCompact E n) : Set (standardMaximalCompact E n)) : ℂ) •
        ∑ q : standardMaximalCompact E n ⧸ J.subgroupOf (standardMaximalCompact E n),
          radicalConstantTerm E B
            (conj E ((Quotient.out q : standardMaximalCompact E n) : GeneralLinear n E) φ) := by
  apply schwartzBruhat_ext
  intro ℓ
  rw [normalizedParabolicConstantTerm_apply]
  have hK : ∀ u : B.unipotentRadical E,
      ∫ k, φ ((k : GeneralLinear n E)⁻¹ * B.leviEmbedding E ℓ *
        ((u : B.parabolic E) : GeneralLinear n E) * k) ∂(standardCompactHaar E n) =
      ((standardCompactHaar E n).real
          (J.subgroupOf (standardMaximalCompact E n) : Set (standardMaximalCompact E n)) : ℂ) *
        ∑ q : standardMaximalCompact E n ⧸ J.subgroupOf (standardMaximalCompact E n),
          φ (((Quotient.out q : standardMaximalCompact E n) : GeneralLinear n E)⁻¹ *
            (B.leviEmbedding E ℓ * ((u : B.parabolic E) : GeneralLinear n E)) *
            (Quotient.out q : standardMaximalCompact E n)) := by
    intro u
    rw [← integral_conj_eq_sum E J hJ φ hφ]
    simp only [mul_assoc]
  simp_rw [hK]
  change _ = _ * (∑ q : standardMaximalCompact E n ⧸ J.subgroupOf (standardMaximalCompact E n),
    radicalConstantTerm E B
      (conj E ((Quotient.out q : standardMaximalCompact E n) : GeneralLinear n E) φ) :
        SchwartzBruhat (B.Levi E)) ℓ
  rw [Submodule.coe_sum, Finset.sum_apply]
  simp only [radicalConstantTerm_apply, conj_apply]
  rw [integral_const_mul, integral_finsetSum]
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [mul_assoc]
    ring
  · intro q _
    have := integrable_radical B (standardRadicalHaar E B)
      (conj E ((Quotient.out q : standardMaximalCompact E n) : GeneralLinear n E) φ) ℓ
    simpa only [conj_apply, mul_assoc] using this

/-- **Formula (1) of Waldspurger IV 3, for invariant distributions.** Let `J ≤ K` be open, let
`φ` be invariant under conjugation by `J`, and let `D` be a linear form on test functions on
the Levi invariant under conjugation by `L ∩ K`. Suppose `r` assigns to every coset `kJ` of
`K / J` an element `r(kJ)` with `k ∈ (L ∩ K)(U ∩ K) r(kJ) J`. Then `D` of the normalized
constant term of `φ` is `mes(J) ∑_{kJ} D(c(r(kJ)))`, where `c(w)` is the un-averaged constant
term of `x ↦ φ(w⁻¹ x w)`. -/
theorem distribution_normalizedParabolicConstantTerm_eq_sum (J : Subgroup (GeneralLinear n E))
    (hJ : IsOpen (J : Set (GeneralLinear n E)))
    [Fintype (standardMaximalCompact E n ⧸ J.subgroupOf (standardMaximalCompact E n))]
    (φ : SchwartzBruhat (GeneralLinear n E)) (hφ : ∀ j ∈ J, ∀ x, φ (j⁻¹ * x * j) = φ x)
    (D : Distribution (B.Levi E))
    (hD : ∀ l : B.Levi E, B.leviEmbedding E l ∈ standardMaximalCompact E n →
      ∀ ψ, D (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ) = D ψ)
    (r : standardMaximalCompact E n ⧸ J.subgroupOf (standardMaximalCompact E n) →
      GeneralLinear n E)
    (hr : ∀ q, ∃ l : B.Levi E, ∃ v : B.unipotentRadical E, ∃ j ∈ J,
      B.leviEmbedding E l ∈ standardMaximalCompact E n ∧
      ((v : B.parabolic E) : GeneralLinear n E) ∈ standardMaximalCompact E n ∧
      ((Quotient.out q : standardMaximalCompact E n) : GeneralLinear n E) =
        B.leviEmbedding E l * ((v : B.parabolic E) : GeneralLinear n E) * r q * j) :
    D (normalizedParabolicConstantTerm E B φ) =
      ((standardCompactHaar E n).real
          (J.subgroupOf (standardMaximalCompact E n) : Set (standardMaximalCompact E n)) : ℂ) *
        ∑ q, D (radicalConstantTerm E B (conj E (r q) φ)) := by
  rw [normalizedParabolicConstantTerm_eq_sum E B J hJ φ hφ, map_smul, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨l, v, j, hj, hl, hv, hq⟩ := hr q
  have hjφ : conj E j φ = φ := schwartzBruhat_ext fun x => by
    rw [conj_apply]
    exact hφ j hj x
  rw [hq, conj_mul, hjφ, conj_mul, radicalConstantTerm_conj E B l hl v hv]
  exact hD l⁻¹ (by rw [map_inv]; exact inv_mem hl) _

end ParahoricCosetConstantTerm

open ParahoricCosetConstantTerm

universe u

/-- **Constant terms of functions invariant under conjugation by an open subgroup.** Let `E` be
a nonarchimedean local field, `K = GL_n(𝒪_E)` with its Haar probability, `P = L U` the standard
parabolic of a block shape `B`, `J` an open subgroup of `GL_n(E)` and `φ` a Schwartz–Bruhat
function invariant under conjugation by `J`.
1. The normalized constant term of `φ` is `mes(J ∩ K)` times the sum over `k ∈ K / (J ∩ K)` of
   the un-averaged constant terms `ℓ ↦ δ_P(ℓ)^{1/2} ∫_U φ(k⁻¹ ℓ u k) du`.
2. For `l ∈ L ∩ K` and `v ∈ U ∩ K`, the un-averaged constant term of `x ↦ ψ((l v)⁻¹ x (l v))`
   is that of `ψ` composed with `ℓ ↦ l⁻¹ ℓ l`.
3. Hence, for a linear form `D` on test functions on `L` invariant under conjugation by
   `L ∩ K` and for representatives `r(kJ)` with `k ∈ (L ∩ K)(U ∩ K) r(kJ) J`,
   `D` of the normalized constant term is `mes(J ∩ K) ∑_{kJ} D(c(r(kJ)))`, where `c(w)` is the
   un-averaged constant term of `x ↦ φ(w⁻¹ x w)`. -/
def ParahoricCosetConstantTermStatement : Prop :=
  ∀ (E : Type u) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {n : ℕ} (B : BlockShape n)
    [MeasurableSpace (standardMaximalCompact E n)] [BorelSpace (standardMaximalCompact E n)]
    [MeasurableSpace (B.unipotentRadical E)] [BorelSpace (B.unipotentRadical E)]
    (J : Subgroup (GeneralLinear n E)) (_hJ : IsOpen (J : Set (GeneralLinear n E)))
    [Fintype (standardMaximalCompact E n ⧸ J.subgroupOf (standardMaximalCompact E n))]
    (φ : SchwartzBruhat (GeneralLinear n E)), (∀ j ∈ J, ∀ x, φ (j⁻¹ * x * j) = φ x) →
    (normalizedParabolicConstantTerm E B φ =
      ((standardCompactHaar E n).real
          (J.subgroupOf (standardMaximalCompact E n) : Set (standardMaximalCompact E n)) : ℂ) •
        ∑ q : standardMaximalCompact E n ⧸ J.subgroupOf (standardMaximalCompact E n),
          radicalConstantTerm E B
            (conj E ((Quotient.out q : standardMaximalCompact E n) : GeneralLinear n E) φ)) ∧
    (∀ (l : B.Levi E), B.leviEmbedding E l ∈ standardMaximalCompact E n →
      ∀ (v : B.unipotentRadical E),
      ((v : B.parabolic E) : GeneralLinear n E) ∈ standardMaximalCompact E n →
      ∀ ψ : SchwartzBruhat (GeneralLinear n E),
      radicalConstantTerm E B
          (conj E (B.leviEmbedding E l * ((v : B.parabolic E) : GeneralLinear n E)) ψ) =
        Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l⁻¹)
          (radicalConstantTerm E B ψ)) ∧
    (∀ (D : Distribution (B.Levi E)),
      (∀ l : B.Levi E, B.leviEmbedding E l ∈ standardMaximalCompact E n →
        ∀ ψ, D (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ) = D ψ) →
      ∀ (r : standardMaximalCompact E n ⧸ J.subgroupOf (standardMaximalCompact E n) →
        GeneralLinear n E),
      (∀ q, ∃ l : B.Levi E, ∃ v : B.unipotentRadical E, ∃ j ∈ J,
        B.leviEmbedding E l ∈ standardMaximalCompact E n ∧
        ((v : B.parabolic E) : GeneralLinear n E) ∈ standardMaximalCompact E n ∧
        ((Quotient.out q : standardMaximalCompact E n) : GeneralLinear n E) =
          B.leviEmbedding E l * ((v : B.parabolic E) : GeneralLinear n E) * r q * j) →
      D (normalizedParabolicConstantTerm E B φ) =
        ((standardCompactHaar E n).real
            (J.subgroupOf (standardMaximalCompact E n) : Set (standardMaximalCompact E n)) : ℂ) *
          ∑ q, D (radicalConstantTerm E B (conj E (r q) φ)))

theorem parahoricCosetConstantTerm : ParahoricCosetConstantTermStatement.{u} := by
  intro E _ _ _ _ n B _ _ _ _ J hJ _ φ hφ
  exact ⟨normalizedParabolicConstantTerm_eq_sum E B J hJ φ hφ,
    fun l hl v hv ψ => radicalConstantTerm_conj E B l hl v hv ψ,
    fun D hD r hr => distribution_normalizedParabolicConstantTerm_eq_sum E B J hJ φ hφ D hD r hr⟩

end Langlands.BaseChange
