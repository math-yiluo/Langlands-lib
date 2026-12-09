import Langlands.Covering.GenuineCuspidalOrbitVanishing
import Langlands.Covering.GenuineEisensteinSeries
import Langlands.Global.LeftCosetFundamentalDomain

/-! # Vanishing of the cuspidal pairing of a Borel Eisenstein series on a cover

Let `E` be a cover of `GL_r(𝔸_K)` with the lifts of the rational points and of the unipotent
radicals, `P` a standard block parabolic subgroup, `Φ` a function on `E` left invariant under the
lifted rational Borel subgroup and the lifted adelic upper unitriangular group, and `χ` a function
left invariant under `σ(P(K))` and under the lifts of the `(a, b)` radical lying in the unipotent
radical of `P`, with vanishing average along the lifted `(a, b)` radical. When the Borel
Eisenstein series `φ = ∑_{B(K) \ GL_r(K)} Φ(σ(γ) ·)` and the pseudo-Eisenstein series
`θ = ∑_{P(K) \ GL_r(K)} χ(σ(γ) ·)` converge absolutely with `∫_{F₀} ∑ |Φ(σ(γ) g)| ∑ |χ(σ(δ) g)|`
finite on a fundamental domain `F₀` of `σ(GL_r(K))`, the product `φ θ` is integrable on `F₀` with
integral zero (`setIntegral_genuineEisensteinSeries_mul_eq_zero`).

The proof unfolds `θ`, then splits the cosets `B(K) \ GL_r(K)` into the orbits of `P(K)`
(`bijective_cosetOrbitMap`), represented by permutation matrices of permutations increasing on the
blocks of `P` (`orbitPermutation`); unfolding each orbit sum (`setIntegral_orbitSum_eq_zero`)
leaves the orbit terms of `setIntegral_orbitTerm_eq_zero`.

See the paired Markdown. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Function Langlands.GeneralLinear Langlands.Global NumberField Multiplicative
open Langlands.GeneralLinear.BorelParabolicOrbits BlockShape
open Langlands.Analysis.FundamentalDomainUnfolding
open scoped ENNReal

universe u v

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

private local instance : MeasurableSpace (Adeles K) := borel _

variable (K) in
/-- The cosets `(P(K) ∩ w⁻¹ B(K) w) \ P(K)` of the stabilizer in `P(K)` of the Borel coset of the
permutation matrix of `w`. -/
abbrev OrbitCosets (P : BlockShape r) (w : Equiv.Perm (Fin r)) :=
  Quotient (QuotientGroup.rightRel ((cosetStabilizer ((singletons r).parabolic K) (P.parabolic K)
    (permutation r K w)).subgroupOf (P.parabolic K)))

/-- The rational points of `GL_r` over a number field form a countable group. -/
theorem countable_rationalGL : Countable (RationalGL K r) := by
  have : Countable K := numberField_countable K
  exact Function.Injective.countable
    (f := fun (g : RationalGL K r) (i j : Fin r) => (g : Matrix (Fin r) (Fin r) K) i j)
    fun g g' hgg => Units.ext (Matrix.ext fun i j => congrFun (congrFun hgg i) j)

section Majorant

variable {E : Type v} [Group E] {s : RationalGL K r →* E}

/-- The images of rational subgroups are countable. -/
theorem countable_map_rational (s : RationalGL K r →* E) (H : Subgroup (RationalGL K r)) :
    Countable (H.map s) := by
  have := countable_rationalGL (K := K) (r := r)
  have hc : ((H.map s : Subgroup E) : Set E).Countable := (Set.countable_range s).mono
    (by rintro _ ⟨t, -, rfl⟩; exact ⟨t, rfl⟩)
  exact hc.to_subtype

omit [NumberField K] in
/-- When `f` is left invariant under `s(P(K))`, the majorant `∑_{γ ∈ P(K) \ GL_r(K)} ‖f(s(γ) g)‖`
of the Eisenstein sum is left invariant under `s(GL_r(K))`. -/
theorem tsum_enorm_rational_mul {B : BlockShape r} {f : E → ℂ}
    (hf : ∀ γ ∈ B.parabolic K, ∀ e, f (s γ * e) = f e) (γ : RationalGL K r) (g : E) :
    ∑' c : RationalParabolicCosets K B, ‖f (s (Quotient.out c) * (s γ * g))‖ₑ =
      ∑' c : RationalParabolicCosets K B, ‖f (s (Quotient.out c) * g)‖ₑ := by
  conv_rhs => rw [← (rationalParabolicCosetsMulRight (K := K) (B := B) γ).tsum_eq]
  refine tsum_congr fun c => ?_
  induction c using Quotient.inductionOn' with
  | h a =>
    change ‖f (s (Quotient.out (Quotient.mk (QuotientGroup.rightRel (B.parabolic K)) a)) *
        (s γ * g))‖ₑ =
      ‖f (s (Quotient.out (Quotient.mk (QuotientGroup.rightRel (B.parabolic K)) (a * γ))) * g)‖ₑ
    rw [genuineEisensteinSeries_term_eq hf, genuineEisensteinSeries_term_eq hf, map_mul,
      mul_assoc]

end Majorant

section Pairing

variable {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MeasurableMul₂ E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

/-- **Vanishing of an unfolded orbit sum.** Under the hypotheses of
`setIntegral_orbitTerm_eq_zero`, for a fundamental domain `D_P` of `σ(P(K))` and a permutation `w`
increasing on the blocks of `P`, the function `g ↦ ∑_{δ} Φ(σ(w) σ(δ) g) χ(σ(δ) g)`, summed over
the cosets `δ ∈ (P(K) ∩ w⁻¹ B(K) w) \ P(K)`, is integrable on `D_P` with integral zero, provided
the sum of the norms has finite integral over `D_P`. -/
theorem setIntegral_orbitSum_eq_zero [CompactSpace (AdeleQuotient K)]
    (U : UnipotentLiftFamily p s) {n : ℕ} (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (l : upperUnipotent r (Adeles K) →* E) (hl : ∀ x, p (l x) = x.val) (hlc : Continuous l)
    (hlrat : ∀ x : upperUnipotent r K, l (rationalUpperUnipotent x) = s x.val)
    (hblock : ∀ {a b : ℕ} (h : a + b = r) (X : Matrix (Fin a) (Fin b) (Adeles K)),
      l ⟨blockUnipotent h X, blockUnipotent_mem_upperUnipotent h X⟩ = U.lift h (ofAdd X))
    {μA : Measure (Adeles K)} (hμA : IsCovolumeOneAdeleHaar μA)
    (μ : Measure E) [μ.IsMulLeftInvariant] [SFinite μ]
    (hsinj : Injective s) (hdisc : IsDiscrete (s.range : Set E))
    {P : BlockShape r} {w : Equiv.Perm (Fin r)} (hw : IsBlockIncreasing P w)
    {DP : Set E} (hDP : IsFundamentalDomain ((P.parabolic K).map s) DP μ)
    (Φ : E → ℂ) (hΦc : Continuous Φ)
    (hΦB : ∀ γ ∈ (singletons r).parabolic K, ∀ e, Φ (s γ * e) = Φ e)
    (hΦN : ∀ x e, Φ (l x * e) = Φ e)
    (χ : E → ℂ) (hχc : Continuous χ) (hχP : ∀ γ ∈ P.parabolic K, ∀ e, χ (s γ * e) = χ e)
    {a b : ℕ} (h : a + b = r)
    (hN : ∀ X, p (U.lift h X) ∈ P.unipotentSubgroup (Adeles K) → ∀ e, χ (U.lift h X * e) = χ e)
    (hcusp : blockUnipotentAverage (U.lift h) χ = 0)
    (hfin : ∫⁻ g in DP, ∑' δ : OrbitCosets K P w,
      ‖Φ (s (permutation r K w) * (s ((Quotient.out δ : P.parabolic K) : RationalGL K r) * g)) *
        χ (s ((Quotient.out δ : P.parabolic K) : RationalGL K r) * g)‖ₑ ∂μ < ∞) :
    IntegrableOn (fun g => ∑' δ : OrbitCosets K P w,
      Φ (s (permutation r K w) * (s ((Quotient.out δ : P.parabolic K) : RationalGL K r) * g)) *
        χ (s ((Quotient.out δ : P.parabolic K) : RationalGL K r) * g)) DP μ ∧
      ∫ g in DP, ∑' δ : OrbitCosets K P w,
        Φ (s (permutation r K w) * (s ((Quotient.out δ : P.parabolic K) : RationalGL K r) * g)) *
          χ (s ((Quotient.out δ : P.parabolic K) : RationalGL K r) * g) ∂μ = 0 := by
  have := countable_rationalGL (K := K) (r := r)
  have := countable_map_rational s (P.parabolic K)
  have := countable_map_rational s
    (cosetStabilizer ((singletons r).parabolic K) (P.parabolic K) (permutation r K w))
  obtain ⟨DO, hDOm, hDOu⟩ := LeftCosetSpace.exists_measurable_fundamentalDomain
    (liftedStabilizer s P w) (hdisc.mono (Subgroup.map_le_range s _))
  have hTS := cosetStabilizer_le ((singletons r).parabolic K) (P.parabolic K) (permutation r K w)
  have hbij := bijective_repProduct_map (H := E) s hsinj hTS
    (fun δ : OrbitCosets K P w => ((Quotient.out δ : P.parabolic K) : RationalGL K r))
    (fun δ => (Quotient.out δ).2)
    (fun t t' δ δ' htd => by
      have h' : ((⟨⟨t, hTS t.2⟩, t.2⟩ : (cosetStabilizer ((singletons r).parabolic K)
          (P.parabolic K) (permutation r K w)).subgroupOf (P.parabolic K)), δ) =
          (⟨⟨t', hTS t'.2⟩, t'.2⟩, δ') :=
        (bijective_mul_out _).1 (Subtype.ext htd)
      obtain ⟨h1, h2⟩ := Prod.mk.inj h'
      have h1' := congrArg Subtype.val (congrArg Subtype.val h1)
      exact ⟨Subtype.ext h1', h2⟩)
    (fun x hx => by
      obtain ⟨⟨t, δ⟩, htd⟩ := (bijective_mul_out ((cosetStabilizer ((singletons r).parabolic K)
        (P.parabolic K) (permutation r K w)).subgroupOf (P.parabolic K))).2 ⟨x, hx⟩
      exact ⟨⟨((t : P.parabolic K) : RationalGL K r), t.2⟩, δ, congrArg Subtype.val htd⟩)
  have hΨm : Measurable fun g => Φ (s (permutation r K w) * g) * χ g :=
    ((hΦc.comp (continuous_const.mul continuous_id)).mul hχc).measurable
  have hunf := setIntegral_tsum_rep_eq μ ((P.parabolic K).map s) (liftedStabilizer s P w)
    (Subgroup.map_mono hTS) hDP hDOm hDOu
    (fun δ : OrbitCosets K P w => s ((Quotient.out δ : P.parabolic K) : RationalGL K r))
    (fun δ => Subgroup.mem_map_of_mem s (Quotient.out δ).2) hbij hΨm
    (orbitTerm_liftedStabilizer_mul Φ χ hΦB hχP) hfin
  refine ⟨⟨(Measurable.tsum fun δ => hΨm.comp (measurable_const_mul _)).aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono fun g => enorm_tsum_le_tsum_enorm) hfin⟩, ?_⟩
  exact hunf.2.trans (setIntegral_orbitTerm_eq_zero U hn hcent hpow l hl hlc hlrat hblock hμA μ hw
    hDOm hDOu Φ hΦc hΦB hΦN χ hχc hχP h hN hcusp hunf.1)

/-- **Vanishing of the cuspidal pairing.** Under the hypotheses of `setIntegral_orbitSum_eq_zero`
on `Φ` and `χ`, let `F₀` be a fundamental domain of `σ(GL_r(K))`. Suppose that the majorant
`M_Φ(g) = ∑_{γ ∈ B(K) \ GL_r(K)} ‖Φ(σ(γ) g)‖` is finite everywhere and that
`∫_{F₀} M_Φ(g) ∑_{δ ∈ P(K) \ GL_r(K)} ‖χ(σ(δ) g)‖` is finite. Then the product of the Borel
Eisenstein series `φ = ∑_{B(K) \ GL_r(K)} Φ(σ(γ) ·)` and of the pseudo-Eisenstein series
`θ = ∑_{P(K) \ GL_r(K)} χ(σ(δ) ·)` is integrable on `F₀`, with integral zero. -/
theorem setIntegral_genuineEisensteinSeries_mul_eq_zero [CompactSpace (AdeleQuotient K)]
    (U : UnipotentLiftFamily p s) {n : ℕ} (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (l : upperUnipotent r (Adeles K) →* E) (hl : ∀ x, p (l x) = x.val) (hlc : Continuous l)
    (hlrat : ∀ x : upperUnipotent r K, l (rationalUpperUnipotent x) = s x.val)
    (hblock : ∀ {a b : ℕ} (h : a + b = r) (X : Matrix (Fin a) (Fin b) (Adeles K)),
      l ⟨blockUnipotent h X, blockUnipotent_mem_upperUnipotent h X⟩ = U.lift h (ofAdd X))
    {μA : Measure (Adeles K)} (hμA : IsCovolumeOneAdeleHaar μA)
    (μ : Measure E) [μ.IsMulLeftInvariant] [SFinite μ]
    (hsinj : Injective s) (hdisc : IsDiscrete (s.range : Set E))
    {F₀ : Set E} (hF₀ : IsFundamentalDomain s.range F₀ μ) {P : BlockShape r}
    (Φ : E → ℂ) (hΦc : Continuous Φ)
    (hΦB : ∀ γ ∈ (singletons r).parabolic K, ∀ e, Φ (s γ * e) = Φ e)
    (hΦN : ∀ x e, Φ (l x * e) = Φ e)
    (χ : E → ℂ) (hχc : Continuous χ) (hχP : ∀ γ ∈ P.parabolic K, ∀ e, χ (s γ * e) = χ e)
    {a b : ℕ} (h : a + b = r)
    (hN : ∀ X, p (U.lift h X) ∈ P.unipotentSubgroup (Adeles K) → ∀ e, χ (U.lift h X * e) = χ e)
    (hcusp : blockUnipotentAverage (U.lift h) χ = 0)
    (hsum : ∀ g, ∑' d : RationalParabolicCosets K (singletons r),
      ‖Φ (s (Quotient.out d) * g)‖ₑ ≠ ∞)
    (hfin : ∫⁻ g in F₀, (∑' d : RationalParabolicCosets K (singletons r),
      ‖Φ (s (Quotient.out d) * g)‖ₑ) *
        ∑' c : RationalParabolicCosets K P, ‖χ (s (Quotient.out c) * g)‖ₑ ∂μ < ∞) :
    IntegrableOn (fun g => genuineEisensteinSeries s (singletons r) Φ g *
      genuineEisensteinSeries s P χ g) F₀ μ ∧
      ∫ g in F₀, genuineEisensteinSeries s (singletons r) Φ g *
        genuineEisensteinSeries s P χ g ∂μ = 0 := by
  classical
  have := countable_rationalGL (K := K) (r := r)
  have := countable_map_rational s (P.parabolic K)
  have := countable_map_rational s ⊤
  obtain ⟨Md, hMd⟩ : ∃ Md : E → ℝ≥0∞, ∀ g, Md g =
      ∑' d : RationalParabolicCosets K (singletons r), ‖Φ (s (Quotient.out d) * g)‖ₑ :=
    ⟨_, fun _ => rfl⟩
  have hΦt : ∀ γ : RationalGL K r, Continuous fun g => Φ (s γ * g) := fun γ =>
    hΦc.comp (continuous_const.mul continuous_id)
  have hχt : ∀ γ : RationalGL K r, Continuous fun g => χ (s γ * g) := fun γ =>
    hχc.comp (continuous_const.mul continuous_id)
  have hMdm : Measurable Md := by
    rw [show Md = fun g => ∑' d : RationalParabolicCosets K (singletons r),
      ‖Φ (s (Quotient.out d) * g)‖ₑ from funext hMd]
    exact Measurable.tsum fun d => (hΦt _).measurable.enorm
  have hMdinv : ∀ γ g, Md (s γ * g) = Md g := fun γ g => by
    rw [hMd, hMd, tsum_enorm_rational_mul hΦB]
  have hφinv : ∀ γ g, genuineEisensteinSeries s (singletons r) Φ (s γ * g) =
      genuineEisensteinSeries s (singletons r) Φ g := genuineEisensteinSeries_rational_mul hΦB
  have hφle : ∀ g, ‖genuineEisensteinSeries s (singletons r) Φ g‖ₑ ≤ Md g := fun g => by
    rw [hMd]; exact enorm_tsum_le_tsum_enorm
  have hθle : ∀ g, ‖genuineEisensteinSeries s P χ g‖ₑ ≤
      ∑' c : RationalParabolicCosets K P, ‖χ (s (Quotient.out c) * g)‖ₑ := fun g =>
    enorm_tsum_le_tsum_enorm
  have hφm : Measurable (genuineEisensteinSeries s (singletons r) Φ) := by
    show Measurable fun g => ∑' d : RationalParabolicCosets K (singletons r),
      Φ (s (Quotient.out d) * g)
    exact Measurable.tsum fun d => (hΦt _).measurable
  have hθm : Measurable (genuineEisensteinSeries s P χ) := by
    show Measurable fun g => ∑' c : RationalParabolicCosets K P, χ (s (Quotient.out c) * g)
    exact Measurable.tsum fun c => (hχt _).measurable
  -- a strict fundamental domain of `σ(P(K))` and the unfolding of `θ`
  obtain ⟨DP, hDPm, hDPu⟩ := LeftCosetSpace.exists_measurable_fundamentalDomain
    ((P.parabolic K).map s) (hdisc.mono (Subgroup.map_le_range s _))
  have hDP : IsFundamentalDomain ((P.parabolic K).map s) DP μ :=
    IsFundamentalDomain.mk' hDPm.nullMeasurableSet hDPu
  have hF₀' : IsFundamentalDomain ((⊤ : Subgroup (RationalGL K r)).map s) F₀ μ := by
    rw [← MonoidHom.range_eq_map]; exact hF₀
  have hbij := bijective_repProduct_map (H := E) s hsinj (le_top : P.parabolic K ≤ ⊤)
    (fun c : RationalParabolicCosets K P => Quotient.out c) (fun _ => Subgroup.mem_top _)
    (fun t t' c c' htc => by
      have h' : ((t, c) : P.parabolic K × RationalParabolicCosets K P) = (t', c') :=
        (bijective_mul_out (P.parabolic K)).1 htc
      exact Prod.mk.inj h')
    (fun x _ => by
      obtain ⟨⟨t, c⟩, htc⟩ := (bijective_mul_out (P.parabolic K)).2 x
      exact ⟨t, c, htc⟩)
  have hA := setLIntegral_tsum_rep_eq μ ((⊤ : Subgroup (RationalGL K r)).map s)
    ((P.parabolic K).map s) (Subgroup.map_mono le_top) hF₀' hDPm hDPu
    (fun c : RationalParabolicCosets K P => s (Quotient.out c))
    (fun c => Subgroup.mem_map_of_mem s (Subgroup.mem_top _)) hbij
    (Ψ := fun g => ‖χ g‖ₑ * Md g) (hχc.measurable.enorm.mul hMdm)
    (fun q x => by
      obtain ⟨γ, hγ, hγe⟩ := Subgroup.mem_map.mp q.2
      simp only [← hγe, hχP γ hγ, hMdinv])
  have hfinA : ∫⁻ g in DP, ‖χ g‖ₑ * Md g ∂μ < ∞ := by
    rw [← hA]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun g => ?_)) hfin
    simp only [hMdinv]
    rw [ENNReal.tsum_mul_right, hMd]
    exact mul_comm _ _
  have hB := setIntegral_tsum_rep_eq μ ((⊤ : Subgroup (RationalGL K r)).map s)
    ((P.parabolic K).map s) (Subgroup.map_mono le_top) hF₀' hDPm hDPu
    (fun c : RationalParabolicCosets K P => s (Quotient.out c))
    (fun c => Subgroup.mem_map_of_mem s (Subgroup.mem_top _)) hbij
    (Ψ := fun g => genuineEisensteinSeries s (singletons r) Φ g * χ g)
    (hφm.mul hχc.measurable)
    (fun q x => by
      obtain ⟨γ, hγ, hγe⟩ := Subgroup.mem_map.mp q.2
      simp only [← hγe, hχP γ hγ, hφinv])
    (by
      refine lt_of_le_of_lt (lintegral_mono fun g => ?_) hfin
      simp only [enorm_mul, hφinv]
      rw [ENNReal.tsum_mul_left, ← hMd]
      exact mul_le_mul' (hφle g) le_rfl)
  have hφθ : ∀ g, ∑' c : RationalParabolicCosets K P,
      genuineEisensteinSeries s (singletons r) Φ (s (Quotient.out c) * g) *
        χ (s (Quotient.out c) * g) =
      genuineEisensteinSeries s (singletons r) Φ g * genuineEisensteinSeries s P χ g :=
    fun g => by
      simp only [hφinv]
      exact tsum_mul_left
  have hint : ∫ g in F₀, genuineEisensteinSeries s (singletons r) Φ g *
      genuineEisensteinSeries s P χ g ∂μ =
      ∫ g in DP, genuineEisensteinSeries s (singletons r) Φ g * χ g ∂μ :=
    (integral_congr_ae (Filter.Eventually.of_forall fun g => (hφθ g).symm)).trans hB.2
  refine ⟨⟨(hφm.mul hθm).aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono fun g => ?_) hfin⟩, ?_⟩
  · simp only [enorm_mul]
    exact mul_le_mul' ((hφle g).trans_eq (hMd g)) (hθle g)
  -- the Bruhat orbits of `P(K)` on `B(K) \ GL_r(K)`
  have : Finite (Quotient (doubleCosetSetoid ((singletons r).parabolic K) (P.parabolic K))) :=
    Finite.of_injective (orbitPermutation P) fun O O' hOO => by
      rw [← mk_permutation_orbitPermutation P O, ← mk_permutation_orbitPermutation P O', hOO]
  have := Fintype.ofFinite
    (Quotient (doubleCosetSetoid ((singletons r).parabolic K) (P.parabolic K)))
  obtain ⟨e, he⟩ : ∃ e : (Σ O : Quotient (doubleCosetSetoid ((singletons r).parabolic K)
      (P.parabolic K)), OrbitCosets K P (orbitPermutation P O)) ≃
        RationalParabolicCosets K (singletons r),
      ∀ x, e x = cosetOrbitMap _ _ (fun O => permutation r K (orbitPermutation P O)) x :=
    ⟨Equiv.ofBijective _ (bijective_cosetOrbitMap _ _ _ (mk_permutation_orbitPermutation P)),
      fun _ => rfl⟩
  have hterm : ∀ (x : Σ O : Quotient (doubleCosetSetoid ((singletons r).parabolic K)
      (P.parabolic K)), OrbitCosets K P (orbitPermutation P O)) (g : E),
      Φ (s (Quotient.out (e x)) * g) = Φ (s (permutation r K (orbitPermutation P x.1)) *
        (s ((Quotient.out x.2 : P.parabolic K) : RationalGL K r) * g)) := fun x g => by
    rw [he]
    show Φ (s (Quotient.out (Quotient.mk (QuotientGroup.rightRel ((singletons r).parabolic K))
      (permutation r K (orbitPermutation P x.1) *
        ((Quotient.out x.2 : P.parabolic K) : RationalGL K r)))) * g) = _
    rw [genuineEisensteinSeries_term_eq hΦB, map_mul, mul_assoc]
  have hφsplit : ∀ g, genuineEisensteinSeries s (singletons r) Φ g =
      ∑ O, ∑' δ : OrbitCosets K P (orbitPermutation P O),
        Φ (s (permutation r K (orbitPermutation P O)) *
          (s ((Quotient.out δ : P.parabolic K) : RationalGL K r) * g)) := fun g => by
    have hs : Summable fun x => Φ (s (Quotient.out (e x)) * g) :=
      e.summable_iff.mpr (Summable.of_enorm (hsum g))
    simp only [hterm] at hs
    unfold genuineEisensteinSeries
    rw [← e.tsum_eq (fun d => Φ (s (Quotient.out d) * g))]
    simp only [hterm]
    rw [hs.tsum_sigma, tsum_fintype]
  have hsplit : ∀ g, genuineEisensteinSeries s (singletons r) Φ g * χ g =
      ∑ O, ∑' δ : OrbitCosets K P (orbitPermutation P O),
        Φ (s (permutation r K (orbitPermutation P O)) *
          (s ((Quotient.out δ : P.parabolic K) : RationalGL K r) * g)) *
            χ (s ((Quotient.out δ : P.parabolic K) : RationalGL K r) * g) := fun g => by
    rw [hφsplit, Finset.sum_mul]
    refine Finset.sum_congr rfl fun O _ => ?_
    rw [← tsum_mul_right]
    refine tsum_congr fun δ => ?_
    rw [hχP _ (Quotient.out δ).2]
  have hfinO : ∀ O, ∫⁻ g in DP, ∑' δ : OrbitCosets K P (orbitPermutation P O),
      ‖Φ (s (permutation r K (orbitPermutation P O)) *
        (s ((Quotient.out δ : P.parabolic K) : RationalGL K r) * g)) *
          χ (s ((Quotient.out δ : P.parabolic K) : RationalGL K r) * g)‖ₑ ∂μ < ∞ :=
    fun O => by
      refine lt_of_le_of_lt (lintegral_mono fun g => ?_) hfinA
      have h1 : ∀ δ : OrbitCosets K P (orbitPermutation P O),
          ‖Φ (s (permutation r K (orbitPermutation P O)) *
            (s ((Quotient.out δ : P.parabolic K) : RationalGL K r) * g)) *
              χ (s ((Quotient.out δ : P.parabolic K) : RationalGL K r) * g)‖ₑ =
            ‖Φ (s (Quotient.out (e ⟨O, δ⟩)) * g)‖ₑ * ‖χ g‖ₑ := fun δ => by
        rw [hterm, enorm_mul, hχP _ (Quotient.out δ).2]
      simp only [h1]
      rw [ENNReal.tsum_mul_right, mul_comm ‖χ g‖ₑ, hMd]
      exact mul_le_mul' (ENNReal.tsum_comp_le_tsum_of_injective
        (e.injective.comp sigma_mk_injective) (fun d => ‖Φ (s (Quotient.out d) * g)‖ₑ)) le_rfl
  have hO := fun O => setIntegral_orbitSum_eq_zero U hn hcent hpow l hl hlc hlrat hblock hμA μ
    hsinj hdisc (orbitPermutation_isBlockIncreasing P O) hDP Φ hΦc hΦB hΦN χ hχc hχP h hN hcusp
    (hfinO O)
  rw [hint, integral_congr_ae (Filter.Eventually.of_forall hsplit),
    integral_finsetSum _ fun O _ => (hO O).1]
  exact Finset.sum_eq_zero fun O _ => (hO O).2

end Pairing

end Langlands.Covering.GenuineAutomorphic
