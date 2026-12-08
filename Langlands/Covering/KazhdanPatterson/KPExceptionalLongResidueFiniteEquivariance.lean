import Langlands.Covering.KazhdanPatterson.KPEisensteinHeightShiftSections
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLinearity

/-!
# Right equivariance of the exceptional long residue under finite adelic translations

Kazhdan and Patterson (§II.1, p. 114) define the normalized long intertwining operator
`Ĩ_{w₀}(·, ω)` as a normalized limit of `I_{w₀}` and factor it into local operators; that it
intertwines the right translation actions is implicit there. This module proves this for right
translation by every element `h` of the cover whose image in `GL_r(𝔸_K)` has trivial archimedean
component, for the data of `KPExceptionalLongResidueLocalFactorizationProperties`.

For `a ∈ GL_r(𝔸_K)` let `δ_a(x) ∈ ℝʳ` be the vector of increments
`log ‖tⱼ(x a)‖ - log ‖tⱼ(x)‖` of the logarithmic Iwasawa norms (`iwasawaHeightIncrement`). It is
left invariant under the upper triangular group and right invariant under the elements `k` of the
standard maximal compact subgroup with `a⁻¹ k a` there. When the archimedean component of `a` is
trivial, the second group is open in the compact group, so `δ_a` takes finitely many values
(`finite_range_iwasawaHeightIncrement`). Let `χ_s` be smooth functions on `ℝʳ` that interpolate
the indicator functions of these values (`exists_contDiff_interpolation`), and
`f_s(x) = χ_s(δ_a(p x)) f(x h)`. These are sections for the same character
(`iwasawaHeightShiftProfile_mul_mem_kpEisensteinSections`) with `∑ₛ f_s = R(h) f`, and the height
character satisfies `exp⟨ν, H(x a)⟩ = exp⟨ν, δ_a(x)⟩ exp⟨ν, H(x)⟩`
(`borelIwasawaHeightCharacter_mul_right`). Hence in the chamber where `l + Re ν - ρ` is dominant
(`IsKPEisensteinDominant`, `ρ` the half sum of the positive roots) the long intertwining
integrals give `Iw ν f (g h) = ∑ₛ E_s(ν) Iw ν f_s g` with entire coefficients `E_s` equal to `1`
at `ν = 0`, and `Iw ν (R(h) f) g = ∑ₛ Iw ν f_s g`. The identity theorem extends both identities
to the domain of holomorphy, and the normalized limits at `0` give
`Ĩ f (g h) = ∑ₛ Ĩ f_s g = Ĩ (R(h) f) g`.

It proves

* `iwasawaHeightIncrement_mul_left`, `iwasawaHeightIncrement_mul_right`,
  `finite_range_iwasawaHeightIncrement`, `borelIwasawaHeightCharacter_mul_right`;
* `exists_contDiff_interpolation`: smooth interpolation of an indicator function on a finite set;
* `isMeromorphicOn_differentiable_mul`: an entire function times a meromorphic function;
* `borelIntertwiningIntegral_finset_sum`: finite linearity of the intertwining integral;
* `kpLongResidue_rightTranslation_of_infinite_eq_one`: the equivariance of `Ĩ`.
-/

noncomputable section

set_option autoImplicit false

open Filter NumberField
open scoped NNReal Manifold _root_.Topology

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.GeneralLinear Langlands.Global PrimitiveAdelicHeight

universe u

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

/-- The vector of increments `log ‖tⱼ(g a)‖ - log ‖tⱼ(g)‖` of the logarithmic Iwasawa norms under
right multiplication by `a`. -/
def iwasawaHeightIncrement (a g : AdelicGL K r) : Fin r → ℝ := fun j =>
  Real.log (((iwasawaNorm K r j (g * a) : ℝ≥0ˣ) : ℝ≥0) : ℝ) -
    Real.log (((iwasawaNorm K r j g : ℝ≥0ˣ) : ℝ≥0) : ℝ)

/-- The increments are left invariant under the adelic upper triangular group. -/
theorem iwasawaHeightIncrement_mul_left (a : AdelicGL K r) {b : AdelicGL K r}
    (hb : b.val.IsUpperTriangular) (g : AdelicGL K r) :
    iwasawaHeightIncrement a (b * g) = iwasawaHeightIncrement a g :=
  funext fun j => iwasawaHeightShift_mul_left a hb g j

/-- The increments are right invariant under every `k` in the standard maximal compact subgroup
with `a⁻¹ k a` in it. -/
theorem iwasawaHeightIncrement_mul_right {a k : AdelicGL K r} (hk : k ∈ standardCompact K r)
    (hk' : a⁻¹ * k * a ∈ standardCompact K r) (g : AdelicGL K r) :
    iwasawaHeightIncrement a (g * k) = iwasawaHeightIncrement a g := by
  funext j
  have hgk : g * k * a = g * a * (a⁻¹ * k * a) := by group
  simp only [iwasawaHeightIncrement]
  rw [hgk, iwasawaNorm_mul_of_mem_standardCompact hk', iwasawaNorm_mul_of_mem_standardCompact hk]

/-- **Finiteness of the increments.** If `a` has trivial archimedean component, the increments
`iwasawaHeightIncrement a` take only finitely many values: they are determined by the standard
compact factor of an Iwasawa decomposition, and on the standard compact subgroup they are locally
constant. -/
theorem finite_range_iwasawaHeightIncrement {a : AdelicGL K r}
    (ha : AdelicGL.infinite K r a = 1) :
    (Set.range (iwasawaHeightIncrement a)).Finite := by
  let φ : standardCompact K r → (Fin r → ℝ) := fun k => iwasawaHeightIncrement a k
  have : CompactSpace (standardCompact K r) :=
    isCompact_iff_compactSpace.mp (isCompact_standardCompact K r)
  have hφ : IsLocallyConstant φ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro k₀
    have hc : Continuous (fun k : standardCompact K r =>
        AdelicGL.finite K r (a⁻¹ * ((k₀ : AdelicGL K r)⁻¹ * k) * a)) :=
      (AdelicGL.finite K r).continuous.comp
        ((continuous_const.mul (continuous_const.mul continuous_subtype_val)).mul
          continuous_const)
    have h1 : AdelicGL.finite K r (a⁻¹ * ((k₀ : AdelicGL K r)⁻¹ * k₀) * a) ∈
        FiniteAdelicGL.standardIntegral K r := by
      rw [inv_mul_cancel, mul_one, inv_mul_cancel, map_one]
      exact (FiniteAdelicGL.standardIntegral K r).one_mem
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      ((FiniteAdelicGL.standardIntegral K r).isOpen.mem_nhds h1)] with k hk
    have hm : (k₀ : AdelicGL K r)⁻¹ * k ∈ standardCompact K r := mul_mem (inv_mem k₀.2) k.2
    have hm' : a⁻¹ * ((k₀ : AdelicGL K r)⁻¹ * k) * a ∈ standardCompact K r := by
      rw [mem_standardCompact_iff] at hm ⊢
      refine ⟨?_, hk⟩
      simpa only [map_mul, map_inv, ha, inv_one, one_mul, mul_one] using hm.1
    have hk_eq : (k : AdelicGL K r) = k₀ * ((k₀ : AdelicGL K r)⁻¹ * k) := by group
    change iwasawaHeightIncrement a k = iwasawaHeightIncrement a k₀
    rw [hk_eq, iwasawaHeightIncrement_mul_right hm hm']
  refine hφ.range_finite.subset ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨b, k, hg, hb, hk⟩ := exists_isStandardIwasawaFactorization K r g
  refine ⟨⟨k, hk⟩, ?_⟩
  change iwasawaHeightIncrement a k = iwasawaHeightIncrement a g
  rw [hg, iwasawaHeightIncrement_mul_left a hb k]

/-- The Iwasawa height character at `g a` is the height character at `g` times the exponential of
the pairing of the parameter with the increments. -/
theorem borelIwasawaHeightCharacter_mul_right (ν : Fin r → ℂ) (a g : AdelicGL K r) :
    borelIwasawaHeightCharacter ν (g * a) =
      Complex.exp (∑ i, (iwasawaHeightIncrement a g i : ℂ) * ν i) *
        borelIwasawaHeightCharacter ν g := by
  unfold borelIwasawaHeightCharacter iwasawaHeightIncrement
  rw [← Complex.exp_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

end Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear _root_.MeasureTheory
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

section General

/-- **Smooth interpolation of an indicator function.** For a finite set `T ⊆ ℝʳ` and a point `s`,
some smooth `χ : ℝʳ → ℂ` equals `1` at `s` and `0` at the other points of `T`: the product over
`s' ∈ T \ {s}` of `‖v - s'‖² / ‖s - s'‖²`, with the Euclidean norm. -/
theorem exists_contDiff_interpolation {r : ℕ} (T : Finset (Fin r → ℝ)) (s : Fin r → ℝ) :
    ∃ χ : (Fin r → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ χ s = 1 ∧
      ∀ s' ∈ T, s' ≠ s → χ s' = 0 := by
  classical
  let q : (Fin r → ℝ) → ℝ := fun v => ∑ i, v i ^ 2
  have hq : ∀ v, q v = 0 → v = 0 := by
    intro v hv
    funext i
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp hv i
      (Finset.mem_univ i)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h
  have hqd : ContDiff ℝ (⊤ : ℕ∞) q := by
    simp only [q]
    fun_prop
  refine ⟨fun v => ((∏ s' ∈ T.erase s, q (v - s') / q (s - s') : ℝ) : ℂ), ?_, ?_, ?_⟩
  · have hreal : ContDiff ℝ (⊤ : ℕ∞)
        (fun v => ∏ s' ∈ T.erase s, q (v - s') / q (s - s')) :=
      contDiff_prod fun s' _ =>
        (hqd.comp (contDiff_id.sub contDiff_const)).div_const _
    exact Complex.ofRealCLM.contDiff.comp hreal
  · have h1 : ∏ s' ∈ T.erase s, q (s - s') / q (s - s') = 1 := by
      refine Finset.prod_eq_one fun s' hs' => div_self fun h0 => ?_
      exact (Finset.ne_of_mem_erase hs') (sub_eq_zero.mp (hq _ h0)).symm
    simp only [h1, Complex.ofReal_one]
  · intro s' hs' hne
    have h0 : ∏ s'' ∈ T.erase s, q (s' - s'') / q (s - s'') = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hs'⟩) (by simp [q])
    simp only [h0, Complex.ofReal_zero]

/-- An entire scalar function times a meromorphic function is meromorphic with the same domain of
holomorphy. -/
theorem isMeromorphicOn_differentiable_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {e f : F → ℂ} {U : Set F} (he : Differentiable ℂ e) (hf : IsMeromorphicOn 𝓘(ℂ, F) f U) :
    IsMeromorphicOn 𝓘(ℂ, F) (fun s => e s * f s) U := by
  rw [isMeromorphicOn_iff] at hf ⊢
  obtain ⟨hUo, hUd, hd, hloc⟩ := hf
  refine ⟨hUo, hUd, he.differentiableOn.mul hd, fun s₀ => ?_⟩
  obtain ⟨W, hWo, hWc, hs, g, k, hg, hne, hk, heq⟩ := hloc s₀
  refine ⟨W, hWo, hWc, hs, g, fun s => e s * k s, hg, hne, he.differentiableOn.mul hk, ?_⟩
  intro s hs'
  change g s * (e s * f s) = e s * k s
  rw [← heq s hs']
  ring

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type w} [Group E]

/-- The intertwining integral of a finite linear combination of functions with integrable
intertwining integrands is the linear combination of their intertwining integrals. -/
theorem borelIntertwiningIntegral_finset_sum [TopologicalSpace E] {p : E →* AdelicGL K r}
    {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)
    (μ : @Measure (Adeles K) (borel (Adeles K))) (w : Equiv.Perm (Fin r)) {ι : Type*}
    (T : Finset ι) (a : ι → ℂ) (F : ι → E → ℂ) {g : E}
    (hF : ∀ i ∈ T, letI : MeasurableSpace (Adeles K) := borel (Adeles K)
      Integrable (borelIntertwiningIntegrand U w (F i) g) (Measure.pi fun _ => μ)) :
    borelIntertwiningIntegral U μ w (fun x => ∑ i ∈ T, a i * F i x) g =
      ∑ i ∈ T, a i * borelIntertwiningIntegral U μ w (F i) g := by
  let _ : MeasurableSpace (Adeles K) := borel (Adeles K)
  have h : borelIntertwiningIntegrand U w (fun x => ∑ i ∈ T, a i * F i x) g = fun Y =>
      ∑ i ∈ T, a i * borelIntertwiningIntegrand U w (F i) g Y :=
    rfl
  unfold borelIntertwiningIntegral
  rw [h, integral_finsetSum T fun i hi => (hF i hi).const_mul (a i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

end General

section KP

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ω : kpPowerCenterPreimage D c →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "L" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ ω

/-- **Equivariance of the normalized long intertwining operator under finite adelic
translations.** For the data of `KPExceptionalLongResidueLocalFactorizationProperties` (a family
`Iw` given, where `l + Re ν - ρ` is in the open dominant chamber, by the long intertwining
integrals of flat families and
meromorphic with domain of holomorphy `V`, and a limit `Ĩ` normalized as the residues along a
nontrivial filter), `Ĩ (R(h) f) = R(h) (Ĩ f)` for every `f ∈ 𝓕₀(ω)` and every `h` whose image in
`GL_r(𝔸_K)` has trivial archimedean component. -/
theorem kpLongResidue_rightTranslation_of_infinite_eq_one [Finite A]
    {μ : @Measure (Adeles K) (borel (Adeles K))} (hμ : IsCovolumeOneAdeleHaar μ)
    {ε : A →* ℂˣ} (hω : IsKPEisensteinCharacter D c σ ε ω) {l : Fin r → ℝ}
    (hl : IsKPEisensteinExponent D c ω l) {Λ : Fin r → Fin r → ℂ → ℂ}
    {Iw : (Fin r → ℂ) → (E → ℂ) → E → ℂ} {V : Set (Fin r → ℂ)}
    (hchamber : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S, ∀ (g : E) (t : Fin r → Ideles K), IsBorelIwasawaDiagonal (p g) t →
        letI := D.adelicTopology
        borelIntertwiningIntegral L μ Fin.revPerm (flatBorelFamily p f ν) g =
          borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν f g)
    (hmero : ∀ f ∈ S, ∀ g : E, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Iw ν f g) V)
    (hfilter : NeBot (𝓝[{ν : Fin r → ℂ | ν ∈ V ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}] 0))
    {Ĩ : (E → ℂ) → E → ℂ} (hres : IsKPExceptionalResidue D S Λ Iw V Ĩ)
    {f : E → ℂ} (hf : f ∈ S) {h : E} (hh : AdelicGL.infinite K r (p h) = 1) :
    Ĩ (Whittaker.rightTranslation ℂ E h f) = Whittaker.rightTranslation ℂ E h (Ĩ f) := by
  classical
  let _ := D.adelicTopology
  have hRf : Whittaker.rightTranslation ℂ E h f ∈ S :=
    rightTranslation_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf h
  -- the finitely many values of the increments and the interpolating profiles
  have hfin := finite_range_iwasawaHeightIncrement hh
  set T := hfin.toFinset with hT
  have hmemT : ∀ x : E, iwasawaHeightIncrement (p h) (p x) ∈ T := fun x =>
    hfin.mem_toFinset.mpr (Set.mem_range_self _)
  choose χ hχ using fun s : Fin r → ℝ => exists_contDiff_interpolation T s
  let fs : (Fin r → ℝ) → E → ℂ := fun s x =>
    χ s (iwasawaHeightIncrement (p h) (p x)) * Whittaker.rightTranslation ℂ E h f x
  have hfs : ∀ s, fs s ∈ S := fun s =>
    iwasawaHeightShiftProfile_mul_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hRf (hχ s).1 (p h)
  have hpick : ∀ (x : E) (s : Fin r → ℝ), s ∈ T →
      s ≠ iwasawaHeightIncrement (p h) (p x) → χ s (iwasawaHeightIncrement (p h) (p x)) = 0 :=
    fun x s _ hne => (hχ s).2.2 _ (hmemT x) (Ne.symm hne)
  -- pointwise identities between flat families
  have hflat₁ : ∀ (ν : Fin r → ℂ) (x : E), flatBorelFamily p f ν (x * h) =
      ∑ s ∈ T, Complex.exp (∑ i, (s i : ℂ) * ν i) * flatBorelFamily p (fs s) ν x := by
    intro ν x
    have hexp : ∑ s ∈ T, Complex.exp (∑ i, (s i : ℂ) * ν i) *
        χ s (iwasawaHeightIncrement (p h) (p x)) =
          Complex.exp (∑ i, (iwasawaHeightIncrement (p h) (p x) i : ℂ) * ν i) := by
      rw [Finset.sum_eq_single (iwasawaHeightIncrement (p h) (p x))
        (fun s hs hne => by rw [hpick x s hs hne, mul_zero])
        (fun hn => absurd (hmemT x) hn), (hχ _).2.1, mul_one]
    simp only [flatBorelFamily_eq_borelIwasawaHeightCharacter, map_mul,
      borelIwasawaHeightCharacter_mul_right, ← hexp, Finset.sum_mul, fs]
    refine Finset.sum_congr rfl fun s _ => ?_
    change _ = _ * (_ * (_ * f (x * h)))
    ring
  have hflat₂ : ∀ (ν : Fin r → ℂ) (x : E),
      flatBorelFamily p (Whittaker.rightTranslation ℂ E h f) ν x =
        ∑ s ∈ T, (1 : ℂ) * flatBorelFamily p (fs s) ν x := by
    intro ν x
    have hone : ∑ s ∈ T, χ s (iwasawaHeightIncrement (p h) (p x)) = 1 := by
      rw [Finset.sum_eq_single (iwasawaHeightIncrement (p h) (p x))
        (fun s hs hne => hpick x s hs hne) (fun hn => absurd (hmemT x) hn), (hχ _).2.1]
    simp only [flatBorelFamily_eq_borelIwasawaHeightCharacter, one_mul, fs, ← Finset.mul_sum,
      ← Finset.sum_mul, hone]
  -- the identities in the dominant chamber
  let W : Set (Fin r → ℂ) := {ν | IsKPEisensteinDominant (fun i => l i + (ν i).re)}
  have hint : ∀ {ν : Fin r → ℂ}, ν ∈ W → ∀ {f₀ : E → ℂ}, f₀ ∈ S → ∀ g : E,
      letI : MeasurableSpace (Adeles K) := borel (Adeles K)
      Integrable (borelIntertwiningIntegrand L Fin.revPerm (flatBorelFamily p f₀ ν) g)
        (Measure.pi fun _ => μ) := fun {ν} hν {f₀} hf₀ g =>
    (kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily D c hOpen hπ hA σ hσ μ hμ hω hl hf₀
      (isFlatBorelFamily_flatBorelFamily _ f₀) hν g).1 Fin.revPerm
  let H : (Fin r → ℂ) → E → ℂ := fun ν g =>
    borelHeightCharacter (fun i => ν (Fin.rev i)) (exists_isBorelIwasawaDiagonal (p g)).choose
  have hHne : ∀ ν g, H ν g ≠ 0 := fun ν g => by
    simp only [H, borelHeightCharacter_eq_exp_sum]
    exact Complex.exp_ne_zero _
  have hcham : ∀ {ν : Fin r → ℂ}, ν ∈ W → ∀ {f₀ : E → ℂ}, f₀ ∈ S → ∀ g : E,
      borelIntertwiningIntegral L μ Fin.revPerm (flatBorelFamily p f₀ ν) g = H ν g * Iw ν f₀ g :=
    fun hν _ hf₀ g => hchamber _ hν _ hf₀ g _ (exists_isBorelIwasawaDiagonal (p g)).choose_spec
  funext g
  -- the entire coefficients relating the integrals at `g h` and at `g`
  let Ecoef : (Fin r → ℝ) → (Fin r → ℂ) → ℂ := fun s ν =>
    Complex.exp (∑ i, (s i : ℂ) * ν i) * H ν g * (H ν (g * h))⁻¹
  have hHd : ∀ g' : E, Differentiable ℂ (fun ν => H ν g') := fun g' =>
    (differentiable_borelHeightCharacter _).comp
      (differentiable_pi.2 fun i => differentiable_apply (Fin.rev i))
  have hEd : ∀ s, Differentiable ℂ (Ecoef s) := fun s =>
    ((Complex.differentiable_exp.comp
      (Differentiable.fun_sum fun i _ => (differentiable_apply i).const_mul _)).mul
        (hHd g)).mul ((hHd (g * h)).inv fun ν => hHne ν (g * h))
  have hH0 : ∀ g' : E, H 0 g' = 1 := fun g' => by
    simp [H, borelHeightCharacter_eq_exp_sum]
  have hE0 : ∀ s, Ecoef s 0 = 1 := fun s => by
    simp [Ecoef, hH0]
  -- the two identities in the dominant chamber
  have hW₁ : ∀ ν ∈ W, Iw ν f (g * h) = ∑ s ∈ T, Ecoef s ν * Iw ν (fs s) g := by
    intro ν hν
    have h1 := hcham hν hf (g * h)
    rw [← borelIntertwiningIntegral_comp_right L μ Fin.revPerm (flatBorelFamily p f ν) g h,
      show (fun x => flatBorelFamily p f ν (x * h)) = fun x =>
        ∑ s ∈ T, Complex.exp (∑ i, (s i : ℂ) * ν i) * flatBorelFamily p (fs s) ν x from
        funext (hflat₁ ν),
      borelIntertwiningIntegral_finset_sum L μ Fin.revPerm T _ _
        (fun s _ => hint hν (hfs s) g)] at h1
    apply mul_left_cancel₀ (hHne ν (g * h))
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hcham hν (hfs s) g]
    have hinv := mul_inv_cancel₀ (hHne ν (g * h))
    simp only [Ecoef]
    linear_combination (-(Complex.exp (∑ i, (s i : ℂ) * ν i) * H ν g * Iw ν (fs s) g)) * hinv
  have hW₂ : ∀ ν ∈ W, Iw ν (Whittaker.rightTranslation ℂ E h f) g = ∑ s ∈ T, Iw ν (fs s) g := by
    intro ν hν
    have h1 := hcham hν hRf g
    rw [show flatBorelFamily p (Whittaker.rightTranslation ℂ E h f) ν = fun x =>
        ∑ s ∈ T, (1 : ℂ) * flatBorelFamily p (fs s) ν x from funext (hflat₂ ν),
      borelIntertwiningIntegral_finset_sum L μ Fin.revPerm T _ _
        (fun s _ => hint hν (hfs s) g)] at h1
    apply mul_left_cancel₀ (hHne ν g)
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [hcham hν (hfs s) g, one_mul]
  -- extension to the domain of holomorphy by the identity theorem
  have hVo : IsOpen V := (hmero f hf g).1
  have hVd : Dense V := (hmero f hf g).2.1
  have hV₁ : ∀ ν ∈ V, Iw ν f (g * h) = ∑ s ∈ T, Ecoef s ν * Iw ν (fs s) g := fun ν hν =>
    (hmero f hf (g * h)).eq_of_eqOn_isOpen
      (isMeromorphicOn_sum T hVo hVd fun s _ =>
        isMeromorphicOn_differentiable_mul (hEd s) (hmero _ (hfs s) g))
      (isOpen_setOf_isKPEisensteinDominant l) (nonempty_setOf_isKPEisensteinDominant l)
      (fun ν' hν' _ _ => hW₁ ν' hν') ν hν hν
  have hV₂ : ∀ ν ∈ V, Iw ν (Whittaker.rightTranslation ℂ E h f) g =
      ∑ s ∈ T, Iw ν (fs s) g := fun ν hν =>
    (hmero _ hRf g).eq_of_eqOn_isOpen
      (isMeromorphicOn_sum T hVo hVd fun s _ => hmero _ (hfs s) g)
      (isOpen_setOf_isKPEisensteinDominant l) (nonempty_setOf_isKPEisensteinDominant l)
      (fun ν' hν' _ _ => hW₂ ν' hν') ν hν hν
  -- the normalized limits at `0`
  have := hfilter
  let N : (Fin r → ℂ) → ℂ := fun ν =>
    (∏ q ∈ Finset.univ.filter (fun q : Fin r × Fin r => q.1 < q.2),
      Λ q.1 q.2 (n * (ν q.1 - ν q.2)))⁻¹
  have hlimE : ∀ s, Tendsto (Ecoef s) (𝓝[{ν : Fin r → ℂ | ν ∈ V ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}] 0) (𝓝 1) := fun s => by
    have h0 := (hEd s).continuous.tendsto 0
    rw [hE0 s] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hL₁ := tendsto_finsetSum T fun s _ => (hlimE s).mul (hres _ (hfs s) g)
  have hL₂ := tendsto_finsetSum T fun s _ => hres _ (hfs s) g
  have he₁ : (fun ν => ∑ s ∈ T, Ecoef s ν * (N ν * Iw ν (fs s) g)) =ᶠ[𝓝[{ν : Fin r → ℂ |
      ν ∈ V ∧ ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}] 0]
      fun ν => N ν * Iw ν f (g * h) := by
    filter_upwards [self_mem_nhdsWithin] with ν hν
    rw [hV₁ ν hν.1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have he₂ : (fun ν => ∑ s ∈ T, N ν * Iw ν (fs s) g) =ᶠ[𝓝[{ν : Fin r → ℂ |
      ν ∈ V ∧ ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}] 0]
      fun ν => N ν * Iw ν (Whittaker.rightTranslation ℂ E h f) g := by
    filter_upwards [self_mem_nhdsWithin] with ν hν
    rw [hV₂ ν hν.1, Finset.mul_sum]
  have hfgh := tendsto_nhds_unique (hres f hf (g * h)) (hL₁.congr' he₁)
  have hRg := tendsto_nhds_unique (hres _ hRf g) (hL₂.congr' he₂)
  change Ĩ (Whittaker.rightTranslation ℂ E h f) g = Ĩ f (g * h)
  rw [hRg, hfgh]
  simp only [one_mul]

end KP

end Langlands.KazhdanPatterson
