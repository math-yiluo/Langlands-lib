import Langlands.Covering.KazhdanPatterson.KPPlaceSetJacquetSwap
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceStepReduction

/-!
# Regrouping the Jacquet integrals by cosets

Steps of the passage from the sum of Jacquet integrals over the rational torus to a finite sum
over the cosets `KPPlaceSetTorusCosets D H S`. First, a summable family `J i = γ i · Λ (q i)` of
complex numbers, indexed by a type with a map `q` to a finite type, has sum
`∑ᶠ q', (∑' i ∈ q⁻¹(q'), γ i) · Λ q'`; the inner sums are `tsum`s of the coefficients `γ i` alone,
and need not converge. Second, under the domination hypothesis of
`integral_tsum_kpJacquetIntegrand`, the family of Jacquet integrals is summable. Third, each
element of `H̃_𝔸(S)` is sent to its coset (`kpPlaceSetCosetOf`), and `Λ_G` at the element is a
scalar (`kpStarTranslationFactor`) times `Λ_G` at the chosen representative of the coset; combined
with `kpJacquetIntegral_mul_eq_kpPlaceSetWhittakerIntegral_mul` this writes each Jacquet integral
as a scalar times `Λ_S` at a coset representative.
-/

noncomputable section

set_option autoImplicit false

universe u v w

open Filter _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

open Langlands.Global.PrimitiveAdelicHeight KTheory
open NormalizedTwoCocycle.Extension (inl projection)
open scoped NNReal ENNReal

attribute [local instance] trivialCoefficientAction

section Regrouping

/-- **Regrouping a summable family by the fibres of a map to a finite type.** If `J` is summable
and `J i = γ i * Λ (q i)` for every `i`, then the sum of `J` is the finite sum over `q'` of the sum
of `γ` over the fibre of `q` above `q'`, times `Λ q'`. No summability of `γ` is assumed: when
`Λ q' ≠ 0` the fibre sum of `γ` converges because that of `J` does, and when `Λ q' = 0` its value
does not matter. -/
theorem tsum_eq_finsum_tsum_ite_mul {ι Q : Type*} [Finite Q] [DecidableEq Q] {J γ : ι → ℂ} {q : ι → Q}
    {Λ : Q → ℂ} (hJ : Summable J) (h : ∀ i, J i = γ i * Λ (q i)) :
    ∑' i, J i = ∑ᶠ q', (∑' i, if q i = q' then γ i else 0) * Λ q' := by
  have : Fintype Q := Fintype.ofFinite Q
  rw [finsum_eq_sum_of_fintype]
  have hJ' (q' : Q) : Summable fun i => if q i = q' then J i else 0 :=
    Summable.of_norm_bounded hJ.norm fun i => by
      split_ifs
      · exact le_rfl
      · rw [norm_zero]
        exact norm_nonneg _
  calc ∑' i, J i = ∑' i, ∑ q' : Q, if q i = q' then J i else 0 := by
        refine tsum_congr fun i => ?_
        rw [Finset.sum_ite_eq]
        simp
    _ = ∑ q' : Q, ∑' i, if q i = q' then J i else 0 :=
        Summable.tsum_finsetSum fun q' _ => hJ' q'
    _ = ∑ q' : Q, (∑' i, if q i = q' then γ i else 0) * Λ q' := by
        refine Finset.sum_congr rfl fun q' _ => ?_
        rw [← tsum_mul_right]
        refine tsum_congr fun i => ?_
        split_ifs with hi
        · rw [h i, hi]
        · rw [zero_mul]

end Regrouping

section Cosets

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (H : ∀ v, Subgroup (D.localCocycle v).Extension)

local notation "V" => KTheory.NumberFieldPlace K

open Classical in
/-- The right coset `(P ∩ T) g` of an element `g` of `T = H̃_𝔸(S) = H̃_𝔸 ∩ G̃_𝔸(S)`, where
`P = H̃_{*,𝔸}(S) = kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S` (restricted to `T` by
`P.subgroupOf T`), as an element of `KPPlaceSetTorusCosets D H S`; for `g ∉ T` it is the coset
of `1`. -/
def kpPlaceSetCosetOf (S : Finset V) (g : D.cocycle.Extension) : KPPlaceSetTorusCosets D H S :=
  if h : g ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S then Quotient.mk'' ⟨g, h⟩
  else Quotient.mk'' 1

/-- An element `g` of `H̃_𝔸(S)` differs on the left from the chosen representative of its coset by
an element of `H̃_{*,𝔸}(S)`. -/
theorem mul_inv_out_kpPlaceSetCosetOf_mem {S : Finset V} {g : D.cocycle.Extension}
    (hg : g ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S) :
    g * ((Quotient.out (kpPlaceSetCosetOf D H S g)).1)⁻¹ ∈
      kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S := by
  rw [kpPlaceSetCosetOf, dite_eq_left hg]
  exact rightRel_subgroupOf_mul_inv_out_mem ⟨g, hg⟩

variable {H} in
open Classical in
/-- The factor `ω'(h) |h|^ν δ_B^{1/2}(h)` of the element `h = g · out(g)⁻¹` of `H̃_{*,𝔸}`, where
`out(g)` is the chosen representative of the coset `kpPlaceSetCosetOf D H S g`, and `|·|^ν` is the
unramified twist `borelTorusTwist`; it is `0` if `h ∉ H̃_{*,𝔸}`. -/
def kpStarTranslationFactor
    (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    (hT : kpAdelicLocalProduct D H ≤ borelTorusPreimage (kpNumberFieldAdelicProjection D))
    (ω' : kpAdelicLocalProduct D H →* ℂˣ) (ν : Fin r → ℂ) (S : Finset V)
    (g : D.cocycle.Extension) : ℂ :=
  if h : g * ((Quotient.out (kpPlaceSetCosetOf D H S g)).1)⁻¹ ∈ kpAdelicLocalProduct D H then
    (((ω' * borelTorusTwist hT ν) ⟨_, h⟩ : ℂˣ) : ℂ) *
      (borelHalfModulus (kpNumberFieldAdelicProjection D) ⟨_, hB h⟩ : ℂ)
  else 0

end Cosets

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- **Summability of the Jacquet integrals.** Under the hypotheses of
`integral_tsum_kpJacquetIntegrand` (`F` continuous, `(η_i)` countable, `l` dominant and
`∑_i ‖F(η_i x)‖ ≤ M weight_{l+ρ}(p(x))` for a finite `M`), the family of Jacquet integrals of `F`
at `η_i` is summable. -/
theorem summable_kpJacquetIntegral [Finite A] (hμ : IsCovolumeOneAdeleHaar μ)
    {l : Fin r → ℝ} (hl : IsKPEisensteinDominant l)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    {F : D.cocycle.Extension → ℂ} (hF : @Continuous _ _ D.adelicTopology _ F)
    {ι : Type*} [Countable ι] (η : ι → D.cocycle.Extension)
    (hdom : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ x : D.cocycle.Extension,
      ∑' i, ‖F (η i * x)‖ₑ ≤ M * ENNReal.ofReal (iwasawaWeight K r (fun i => l i + borelRho r i)
        (kpNumberFieldAdelicProjection D x))) :
    letI := D.adelicTopology
    Summable fun i =>
      kpJacquetIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ F (η i) := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have : BorelSpace (Adeles K) := ⟨rfl⟩
  have := adeles_secondCountableTopology K
  have := D.adelic_isTopologicalGroup hOpen
  set U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  obtain ⟨M, hM, hbound⟩ := hdom
  let η₀ := (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹
  let ñ := fun Y : permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹ → Adeles K =>
    borelUnipotentLift U (weylInversionMatrix Fin.revPerm Y)
  have hñ : Continuous ñ := continuous_borelUnipotentLift_weylInversionMatrix U Fin.revPerm
  have hψY : Continuous fun Y : permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹ →
      Adeles K => ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Y)) : Circle) : ℂ) :=
    continuous_subtype_val.comp
      (hψ.comp (continuous_simpleRootEntrySum.comp (continuous_weylInversionMatrix _)).neg)
  have hcont (i : ι) : Continuous (kpJacquetIntegrand U ψ F (η i)) :=
    (hF.comp (continuous_const.mul hñ)).mul hψY
  have hterm (i : ι) (Y) : ‖kpJacquetIntegrand U ψ F (η i) Y‖ₑ = ‖F (η i * (η₀ * ñ Y))‖ₑ := by
    simp only [kpJacquetIntegrand, enorm_mul, mul_assoc]
    rw [← ofReal_norm (((ψ _ : Circle) : ℂ)), Circle.norm_coe, ENNReal.ofReal_one, mul_one]
  have hint := integrable_iwasawaWeight_weylInversion D hOpen hπ hA σ hσ μ hμ hl
  have hfin : ∫⁻ Y, ENNReal.ofReal (iwasawaWeight K r (fun i => l i + borelRho r i)
      (kpNumberFieldAdelicProjection D (η₀ * ñ Y))) ∂(Measure.pi fun _ => μ) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun Y =>
      (iwasawaWeight_pos K r _ _).le)).mp hint.hasFiniteIntegral).ne
  have hsum : ∑' i, ∫⁻ Y, ‖kpJacquetIntegrand U ψ F (η i) Y‖ₑ ∂(Measure.pi fun _ => μ) ≠ ⊤ := by
    rw [← lintegral_tsum fun i => (hcont i).aemeasurable.enorm]
    refine ne_top_of_le_ne_top (?_ : ∫⁻ Y, M * ENNReal.ofReal (iwasawaWeight K r
      (fun i => l i + borelRho r i) (kpNumberFieldAdelicProjection D (η₀ * ñ Y)))
        ∂(Measure.pi fun _ => μ) ≠ ⊤) (lintegral_mono fun Y => ?_)
    · rw [lintegral_const_mul' _ _ hM]
      exact ENNReal.mul_ne_top hM hfin
    · simp only [hterm]
      exact hbound _
  refine Summable.of_enorm (ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum fun i => ?_))
  exact enorm_integral_le_lintegral_enorm _

local notation "V" => KTheory.NumberFieldPlace K
local notation "W" => permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹

/-- **Moving `Λ_G` to the coset representative.** If `f` satisfies the induced law of
`𝓕_*(ω')` and `g ∈ H̃_𝔸(S)`, then for every set `G`, `Λ_G(g, f_ν)` is `kpStarTranslationFactor`
at `g` times `Λ_G` at the chosen representative of the coset `kpPlaceSetCosetOf D H S g`. -/
theorem kpPlaceSetWhittakerIntegral_flatBorelFamily_eq_mul_out
    {H : ∀ v, Subgroup (D.localCocycle v).Extension}
    (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    (hT : kpAdelicLocalProduct D H ≤ borelTorusPreimage (kpNumberFieldAdelicProjection D))
    (ω' : kpAdelicLocalProduct D H →* ℂˣ) {f : D.cocycle.Extension → ℂ}
    (hf : letI := D.adelicTopology; IsBorelInducedLaw (kpNumberFieldAdelicProjection D)
      (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (kpAdelicLocalProduct D H) hB ω' f)
    (ψ : AddChar (Adeles K) Circle) (G : Set D.cocycle.Extension) (ν : Fin r → ℂ)
    {S : Finset V} {g : D.cocycle.Extension}
    (hg : g ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S) :
    letI := D.adelicTopology
    kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ G
        (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) g =
      kpStarTranslationFactor D hB hT ω' ν S g *
        kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ G
          (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν)
          (Quotient.out (kpPlaceSetCosetOf D H S g)).1 := by
  let := D.adelicTopology
  have hm : g * ((Quotient.out (kpPlaceSetCosetOf D H S g)).1)⁻¹ ∈ kpAdelicLocalProduct D H :=
    (mul_inv_out_kpPlaceSetCosetOf_mem D H hg).1
  have hlaw := isBorelInducedLaw_of_isFlatBorelFamily
    (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) hB hT hf
    (isFlatBorelFamily_flatBorelFamily _ f) ν
  have hgm : g = ((⟨_, hm⟩ : kpAdelicLocalProduct D H) : D.cocycle.Extension) *
      (Quotient.out (kpPlaceSetCosetOf D H S g)).1 := by
    simp only [inv_mul_cancel_right]
  conv_lhs => rw [hgm]
  rw [kpPlaceSetWhittakerIntegral_mul_left _ μ ψ G hlaw, kpStarTranslationFactor, dite_eq_left hm]

/-- **The Jacquet integral through the coset representative.** Under the hypotheses of
`kpJacquetIntegral_mul_eq_kpPlaceSetWhittakerIntegral_mul`, suppose moreover that `f` satisfies the
induced law of `𝓕_*(ω')`, that every component of the family `x` lies in the local torus
preimage, and that the reference integral `κ` is nonzero. Then the Jacquet integral of `f_ν` at
`D.coverMap x` is `(β(x) / κ) · kpStarTranslationFactor(η)` times `Λ_S(f_ν)` at the chosen
representative of the coset of `η = D.coverMap (D.restrictIn S x)` in
`KPPlaceSetTorusCosets D H S`. -/
theorem kpJacquetIntegral_eq_mul_kpPlaceSetWhittakerIntegral_out
    (Φ : ∀ v, (D.localCocycle v).Extension → ℂ)
    (hμ : letI : MeasurableSpace (Adeles K) := borel (Adeles K); μ.IsAddHaarMeasure)
    {H : ∀ v, Subgroup (D.localCocycle v).Extension}
    (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    (hT : kpAdelicLocalProduct D H ≤ borelTorusPreimage (kpNumberFieldAdelicProjection D))
    (ω' : kpAdelicLocalProduct D H →* ℂˣ)
    {S : Finset V} (hSt : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces n)
    (hSinf : ∀ w : NumberField.InfinitePlace K, (Sum.inr w : V) ∈ S)
    (f : D.cocycle.Extension → ℂ) (F : ∀ v, (D.localCocycle v).Extension → ℂ)
    (hF : ∀ v ∉ S, ∀ k ∈ D.liftedLevel v, F v k = 1)
    (hf : ∀ x : D.RestrictedLocalCovers, f (D.coverMap x) = ∏ᶠ v, F v (x v))
    (hΦ : ∀ v ∉ S, F v = Φ v)
    (hlaw : letI := D.adelicTopology; IsBorelInducedLaw (kpNumberFieldAdelicProjection D)
      (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (kpAdelicLocalProduct D H) hB ω' f)
    (ν : Fin r → ℂ) (ψ : AddChar (Adeles K) Circle)
    (x xb : D.RestrictedLocalCovers) (hx : ∀ v, x v ∈ kpLocalTorusPreimage D v)
    (hxb : D.coverMap xb = (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹)
    (a' : (W → Adeles K) → ℂ)
    (hκ : kpPlaceSetSplitIntegral μ (S : Set V) a'
        (Set.indicator {Z | D.coverMap (kpWeylUnipotentFamily D hA Z) ∈ kpPlaceSetCover D S}
          (kpAwayWhittakerFactor D hA Φ (S : Set V) ν ψ xb)) ≠ 0) :
    letI := D.adelicTopology
    kpJacquetIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
        (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) (D.coverMap x) =
      (kpPlaceSetSplitIntegral μ (S : Set V) a'
            (kpAwayWhittakerFactor D hA Φ (S : Set V) ν ψ (x * xb)) /
          kpPlaceSetSplitIntegral μ (S : Set V) a'
            (Set.indicator {Z | D.coverMap (kpWeylUnipotentFamily D hA Z) ∈ kpPlaceSetCover D S}
              (kpAwayWhittakerFactor D hA Φ (S : Set V) ν ψ xb)) *
        kpStarTranslationFactor D hB hT ω' ν S (D.coverMap (D.restrictIn (S : Set V) x))) *
      kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
        (kpPlaceSetCover D S : Set D.cocycle.Extension)
        (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν)
        (Quotient.out (kpPlaceSetCosetOf D H S (D.coverMap (D.restrictIn (S : Set V) x)))).1 := by
  let := D.adelicTopology
  have hgT : D.coverMap (D.restrictIn (S : Set V) x) ∈
      kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S := by
    refine ⟨(coverMap_mem_kpAdelicTorusPreimage_iff D _).mpr fun w => ?_,
      (mem_kpPlaceSetCover_iff D S _).mpr ⟨_, fun w hw => ?_, rfl⟩⟩
    · by_cases hw : w ∈ (S : Set V)
      · rw [RestrictedProductCocycleData.restrictIn_apply_of_mem _ hw]
        exact hx w
      · rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem _ hw]
        exact one_mem _
    · rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem _ hw]
      exact one_mem _
  have hswap := kpJacquetIntegral_mul_eq_kpPlaceSetWhittakerIntegral_mul D hA Φ hOpen hπ σ hσ μ
    hμ hSt hSinf f F hF hf hΦ ν ψ x xb hxb a'
  rw [kpPlaceSetWhittakerIntegral_flatBorelFamily_eq_mul_out D hOpen hπ hA σ hσ μ hB hT ω' hlaw ψ
    _ ν hgT] at hswap
  rw [← mul_div_cancel_right₀ (kpJacquetIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
    μ ψ (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) (D.coverMap x)) hκ, hswap]
  ring

end Cover

end Langlands.KazhdanPatterson
