import Langlands.Endoscopy.Weighted.ResidualAverage
import Langlands.Endoscopy.Weighted.CentralProjection.LieFactorsProof

/-! # Averaging inflated tests in weighted Lie orbital integrals -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory QuotientIntegration MulAction ActionOrbital
open scoped Classical

universe s l g a b i v

/-- A function on a compact open subgroup that descends to a finite quotient
has normalized integral equal to the arithmetic mean of its values there. -/
private lemma finite_average {G B : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [Group B] [Fintype B]
    (dg : Measure G) [dg.IsHaarMeasure] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (π : K →* B) (hπ : Function.Surjective π) (ho : IsOpen (π.ker : Set K))
    (f : G → ℂ) (c : B → ℂ) (hf : ∀ k : K, f k = c (π k)) :
    IntegrableOn f (K : Set G) dg ∧
    (dg.real (K : Set G) : ℂ)⁻¹ * (∫ k in (K : Set G), f k ∂dg) =
      (Fintype.card B : ℂ)⁻¹ * ∑ b, c b := by
  have hm := K.isOpen.measurableSet
  have hi : IntegrableOn f (K : Set G) dg := by
    apply ContinuousOn.integrableOn_compact' hK hm
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro k
    refine (continuousAt_const (y := c (π k))).congr ?_
    have hO : IsOpen ((fun z : K => k⁻¹ * z) ⁻¹' (π.ker : Set K)) :=
      ho.preimage ((continuous_const.mul continuous_subtype_val).subtype_mk _)
    filter_upwards [hO.mem_nhds (x := k) (by simp)] with z hz
    change π (k⁻¹ * z) = 1 at hz
    rw [map_mul, map_inv, inv_mul_eq_one] at hz
    exact (congrArg c hz).trans (hf z).symm
  refine ⟨hi, ?_⟩
  choose r hr using hπ
  let t (b : B) (g : G) := (r b).val * g
  have he (b : B) : MeasurableEmbedding (t b) :=
    (MeasurableEquiv.mulLeft (r b).val).measurableEmbedding
  have ht (b : B) : MeasurePreserving (t b) (dg.restrict K) (dg.restrict K) := by
    have hpre : (t b) ⁻¹' (K : Set G) = K :=
      Set.ext fun _ => K.toSubgroup.mul_mem_cancel_left (r b).property
    have hp : MeasurePreserving (t b) dg dg := measurePreserving_mul_left dg (r b).val
    simpa only [hpre] using hp.restrict_preimage_emb (he b) (K : Set G)
  have hs (k : K) : ∑ b, f (t b k) = ∑ b, c b := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight (π k)) c)
    apply Finset.sum_congr rfl
    intro b _
    change f ((r b * k : K).val) = c (b * π k)
    rw [hf, map_mul, hr]
  have hm0 : (dg.real (K : Set G) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos
      (K.isOpen.measure_pos dg ⟨1, K.one_mem⟩).ne' hK.measure_ne_top).ne'
  have hn : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_mul_eq_inv_mul_iff hm0 hn, mul_comm _ (Fintype.card B : ℂ),
    mul_comm _ (dg.real (K : Set G) : ℂ)]
  calc
    (Fintype.card B : ℂ) * (∫ k in (K : Set G), f k ∂dg) =
        ∑ b, ∫ k in (K : Set G), f (t b k) ∂dg := by
      simp only [fun b => (ht b).integral_comp (he b) f, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    _ = ∫ k in (K : Set G), ∑ b, f (t b k) ∂dg := by
      exact (integral_finsetSum Finset.univ (f := fun b => f ∘ t b)
        fun b _ => (ht b).integrable_comp_emb (he b) |>.mpr hi).symm
    _ = ∫ _ in (K : Set G), ∑ b, c b ∂dg := setIntegral_congr_fun hm fun k hk => hs ⟨k, hk⟩
    _ = _ := by rw [setIntegral_const, Complex.real_smul]

/-- Expansion by fibres of the additive reduction, including off the lattice. -/
private lemma inflation_eq_sum {L A : Type*} [AddCommGroup L] [AddCommGroup A] [Fintype A]
    (T : AddSubgroup L) (p : T →+ A) (ψ : A → ℂ) (y : L) :
    (if h : y ∈ T then ψ (p ⟨y, h⟩) else 0) =
      ∑ z : A, ψ z * unitTest {u : L | ∃ h : u ∈ T, p ⟨u, h⟩ = z} y := by
  by_cases hy : y ∈ T
  · simp [unitTest, Set.indicator, hy, eq_comm (a := p ⟨y, hy⟩)]
  · simp [unitTest, Set.indicator, hy]

/-- Translating the orbit argument by `k` exchanges the action on the test
with right translation of the vertices. -/
private lemma translate_integral {G L : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G L] (x : L)
    [MeasurableSpace (LeftQuotient (stabilizer G x))]
    [BorelSpace (LeftQuotient (stabilizer G x))]
    (ν : Measure (LeftQuotient (stabilizer G x))) (k : G)
    (hk : MeasurePreserving (rightTranslate (stabilizer G x) k) ν ν)
    {I : Type*} [Finite I] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (Y : LeftQuotient (stabilizer G x) → I → V)
    (f : L → ℂ) :
    arthurIntegral ν μ Y (orbitFunction G x (fun y => f (k • y))) =
      arthurIntegral ν μ (Y ∘ rightTranslate (stabilizer G x) k) (orbitFunction G x f) := by
  unfold arthurIntegral
  rw [← hk.integral_comp (rightTranslate _ k).measurableEmbedding]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  intro q
  induction q using Quotient.inductionOn with
  | h g =>
    simp only [arthurIntegrand, Function.comp_apply, rightTranslate_mk, orbitFunction,
      descend_mk, mul_inv_rev, mul_smul, smul_inv_smul]

/-- Normalized compact averaging amounts to finite averaging on the grade,
for either the translated test or the translated weight. -/
theorem residualAverage : ResidualAverageStatement.{s,l,g,a,b,i,v} := by
  intro F _ _ _ _ L _ _ _ _ _ G _ _ _ _ _ _ _ _ x hx _ _ ν _ hν
    I _ V _ _ _ _ _ μ _ Y K₀ hY dg _ K hK A _ _ B _ _ _ π hπ ho T p hp ht he φ
    rea avg J moved shifted mass
  have hi (ψ : A → ℂ) : Integrable (arthurIntegrand μ Y (orbitFunction G x (rea ψ))) ν := by
    let := Fintype.ofFinite A
    let U (z : A) := {y : L | ∃ h : y ∈ T, p ⟨y, h⟩ = z}
    have hu (z : A) := CentralProjection.lieFactors.{g,l,0,i,v}.2 G x hx ν μ Y K₀ hY
      (U z) (hp z).1 (hp z).2
    have hexp : arthurIntegrand μ Y (orbitFunction G x (rea ψ)) = fun q =>
        ∑ z, ψ z * arthurIntegrand μ Y (orbitFunction G x (unitTest (U z))) q := by
      funext q
      induction q using Quotient.inductionOn with
      | h g =>
        simp only [arthurIntegrand, orbitFunction, descend_mk, rea, inflation_eq_sum T p ψ,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _
    rw [hexp]
    exact integrable_finsetSum _ fun z _ => (hu z).const_mul (ψ z)
  have htranslate (k : G) : moved k⁻¹ = shifted k := by
    simp only [moved, shifted, J, weightedLieIntegral, inv_inv]
    rw [translate_integral x ν k (hν k) μ Y (rea φ)]
  let φb (b : B) (z : A) := φ (b • z)
  let c (b : B) := J (rea (φb b))
  have hact (k : K) : (fun y => rea φ (k.val • y)) = rea (φb (π k)) := by
    funext y
    by_cases hy : y ∈ T
    · simp only [rea, dite_eq_left hy, dite_eq_left (ht k ⟨y, hy⟩), he k ⟨y, hy⟩, φb]
    · have hky : k.val • y ∉ T := by
        intro h
        apply hy
        have h' : k.val⁻¹ • k.val • y ∈ T := ht k⁻¹ ⟨_, h⟩
        rwa [inv_smul_smul] at h'
      simp only [rea, dite_eq_right hy, dite_eq_right hky]
  have hm (k : K) : moved k.val = c (π k)⁻¹ := by
    rw [← map_inv]
    exact congrArg J (hact k⁻¹)
  have hs (k : K) : shifted k.val = c (π k) := by
    rw [← htranslate]
    change moved (k⁻¹ : K).val = c (π k)
    rw [hm, map_inv, inv_inv]
  obtain ⟨him, hem⟩ := finite_average dg K hK π hπ ho moved (fun b => c b⁻¹) hm
  obtain ⟨his, hes⟩ := finite_average dg K hK π hπ ho shifted c hs
  have hlin : arthurIntegrand μ Y (orbitFunction G x (rea avg)) = fun q =>
      (Fintype.card B : ℂ)⁻¹ * ∑ b, arthurIntegrand μ Y (orbitFunction G x (rea (φb b))) q := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      by_cases hy : g⁻¹ • x ∈ T
      · simp only [arthurIntegrand, orbitFunction, descend_mk, rea, dite_eq_left hy, avg, φb,
          ← Finset.mul_sum]
        exact mul_left_comm _ _ _
      · simp [arthurIntegrand, orbitFunction, rea, hy]
  have havg : J (rea avg) = (Fintype.card B : ℂ)⁻¹ * ∑ b, c b := by
    dsimp only [c, J, weightedLieIntegral, arthurIntegral]
    rw [hlin, integral_const_mul, integral_finsetSum _ (fun b _ => hi (φb b)),
      ← Finset.mul_sum, mul_left_comm]
  refine ⟨hi, htranslate, him, his, hem.trans ?_, hes.trans havg.symm⟩
  rw [havg]
  exact congrArg ((Fintype.card B : ℂ)⁻¹ * ·) (Equiv.sum_comp (Equiv.inv B) c)

end Langlands.Endoscopy.Weighted
