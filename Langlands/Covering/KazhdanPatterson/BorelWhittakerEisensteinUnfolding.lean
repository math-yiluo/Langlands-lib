import Langlands.Covering.GenuineBorelEisensteinUnfolding
import Langlands.Covering.KazhdanPatterson.BorelWhittakerWeylUnfolding

/-! # The Whittaker coefficient of a convergent Borel Eisenstein series on a central cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.GeneralLinear Langlands.Global Langlands.Covering.GenuineAutomorphic
open NumberField Filter
open scoped ENNReal

universe u v

section Matrix

variable {r : ℕ} {R : Type*} [CommRing R]

/-- The upper unitriangular matrix with the strictly upper entries of `X` has the same entry sum
on the first superdiagonal as `X`. -/
theorem simpleRootEntrySum_borelMatrixUpperUnipotent (X : Matrix (Fin r) (Fin r) R) :
    simpleRootEntrySum (borelMatrixUpperUnipotent X).val.val = simpleRootEntrySum X :=
  simpleRootEntrySum_congr fun i j hij => by
    have hlt : i < j := by
      rw [Fin.lt_def]
      omega
    exact unitriangularEntryEquiv_symm_apply_upper _ hlt

/-- The minus-pattern matrix with coordinates `Y` on the inversions of `w⁻¹` is the upper
unitriangular matrix with the strictly upper entries of `weylInversionMatrix w Y`. -/
theorem weylMinusPatternEquiv_symm_val (w : Equiv.Perm (Fin r))
    (Y : permutationInversions r w⁻¹ → R) :
    ((unitriangularPatternEquiv (weylMinusPattern w⁻¹) (weylMinusTransitive w⁻¹)).symm
        (Y ∘ (weylMinusEntryEquiv w⁻¹).symm)).val =
      borelMatrixUpperUnipotent (weylInversionMatrix w Y) := by
  symm
  apply unitriangularEntryEquiv.injective
  funext ij
  rw [borelMatrixUpperUnipotent, unitriangularEntryEquiv.apply_symm_apply,
    unitriangularPatternEquiv_symm_entry]
  have he : ij.val ∈ permutationInversions r w⁻¹ ↔ weylMinusPattern w⁻¹ ij.val.1 ij.val.2 :=
    mem_permutationInversions_iff r w⁻¹ ij.val
  by_cases h : ij.val ∈ permutationInversions r w⁻¹
  · simp only [weylInversionMatrix, Matrix.of_apply, unitriangularPatternExtension,
      dite_eq_left h, dite_eq_left (he.mp h)]
    rfl
  · simp only [weylInversionMatrix, Matrix.of_apply, unitriangularPatternExtension,
      dite_eq_right h, dite_eq_right (fun h' => h (he.mpr h'))]

end Matrix

section Unfolding

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  {s : RationalGL K r →* E}

local notation "W" => Equiv.Perm (Fin r)
local notation "N" => FullUpper (Adeles K) r
local notation "Q" => RationalParabolicCosets K (BlockShape.singletons r)

private def borelPatternBruhatCosets : (Σ w : W, WeylMinus K w⁻¹) ≃ Q :=
  (Equiv.sigmaCongrRight fun w => weylMinusEquiv (R := K) w⁻¹).trans borelBruhatCosets

variable [TopologicalSpace E] [ContinuousMul E] {p : E →* AdelicGL K r}
  (U : UnipotentLiftFamily p s) (l : upperUnipotent r (Adeles K) →* E)
  (f : E → ℂ) (hf : Continuous f)

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
private local instance : MeasurableSpace N := borel _
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (w : W) : MeasurableSpace (WeylMinus (Adeles K) w⁻¹) := borel _
private local instance (w : W) : BorelSpace (WeylMinus (Adeles K) w⁻¹) := ⟨rfl⟩

variable (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)

local notation "D" => patternAdeleDomain K (fullUpperPattern (r := r)) fullUpperTransitive
local notation "ν" => patternAdeleMeasure K (fullUpperPattern (r := r)) fullUpperTransitive μ
local notation "S" => borelWeylSection s l f
local notation "series" => genuineEisensteinSeries s (BlockShape.singletons r) f

variable (hl : IsCompatibleBorelLift U l) (hlc : Continuous l)
  (hlrat : ∀ a : upperUnipotent r K, l (rationalUpperUnipotent a) = s a.val)
  (hfB : ∀ γ ∈ (BlockShape.singletons r).parabolic K, ∀ e, f (s γ * e) = f e)

include hlrat hfB in
omit [TopologicalSpace E] [ContinuousMul E] in
private theorem borelWeylSection_term_eq (g : E) (w : W) (q : WeylMinus K w⁻¹) (x : N) :
    f (s (Quotient.out (borelPatternBruhatCosets ⟨w, q⟩)) * (l x.val * g)) =
      S g w (weylMinusRational w⁻¹ K q * x) := by
  change f (s (Quotient.out (borelBruhatCosets ⟨w, weylMinusEquiv w⁻¹ q⟩)) * (l x.val * g)) = _
  rw [borelBruhatCosets_apply, genuineEisensteinSeries_term_eq hfB]
  change f (s (permutation r K w⁻¹ * q.val.val) * (l x.val * g)) =
    f (s (permutation r K w⁻¹) * l (rationalUpperUnipotent q.val * x.val) * g)
  simp only [map_mul, hlrat, mul_assoc]

include hf hlc in
private theorem continuous_borelWeylSection (g : E) (w : W) : Continuous (S g w) :=
  hf.comp ((continuous_const.mul (hlc.comp continuous_subtype_val)).mul continuous_const)

include hl in
omit [ContinuousMul E] in
private theorem borelWeylSection_plus_invariant {n : ℕ} (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (hlp : ∀ x, p (l x) = x.val)
    (hfu : ∀ {a b : ℕ} (h : a + b = r) (Y : AdelicBlockUnipotent K a b) (e : E),
      f (U.lift h Y * e) = f e)
    (g : E) (w : W) (y : WeylPlus (Adeles K) w⁻¹) (x : N) :
    S g w (weylPlusInclusion w⁻¹ y * x) = S g w x := by
  let P := s (permutation r K w⁻¹)
  change f (P * l (y.val * x.val) * g) = f (P * l x.val * g)
  rw [map_mul, show P * (l y.val * l x.val) * g =
    (P * l y.val * P⁻¹) * (P * l x.val * g) by group]
  have he := borelLift_weylPlus_conjugate U hn hcent hpow l hlp w⁻¹ y
  change P * l y.val * P⁻¹ = _ at he
  rw [he, invariant_borelLift_of_block U l hl f hfu]

include hμ hl in
omit [ContinuousMul E] in
/-- The twisted minus integral of the Weyl section in the coordinates of `N_w(𝔸_K)`. -/
private theorem borelWeylSection_twisted_coordinate_integral (ψ : AddChar (Adeles K) Circle)
    (g : E) (w : W) :
    (∫ y : WeylMinus (Adeles K) w⁻¹, S g w (weylMinusInclusion w⁻¹ y) *
        simpleRootTwist ψ (weylMinusInclusion w⁻¹ y).val
        ∂(patternAdeleMeasure K (weylMinusPattern w⁻¹) (weylMinusTransitive w⁻¹) μ)) =
      ∫ Y, borelIntertwiningIntegrand U w f g Y *
        ((ψ (-simpleRootEntrySum (weylInversionMatrix w Y)) : Circle) : ℂ)
        ∂(Measure.pi fun _ => μ) := by
  have := hμ.1
  let c := unitriangularPatternHomeomorph (R := Adeles K) (weylMinusPattern w⁻¹)
    (weylMinusTransitive w⁻¹)
  let reindex := MeasurableEquiv.piCongrLeft
    (fun _ : UnitriangularPatternEntry (weylMinusPattern w⁻¹) => Adeles K) (weylMinusEntryEquiv w⁻¹)
  let e := reindex.trans c.symm.toMeasurableEquiv
  have he : MeasurePreserving e (Measure.pi fun _ => μ)
      (patternAdeleMeasure K (weylMinusPattern w⁻¹) (weylMinusTransitive w⁻¹) μ) :=
    (show MeasurePreserving c.symm _ _ from ⟨c.symm.measurable, rfl⟩).comp
      (measurePreserving_piCongrLeft (fun _ => μ) (weylMinusEntryEquiv w⁻¹))
  have hidx (Y : permutationInversions r w⁻¹ → Adeles K) :
      reindex Y = Y ∘ (weylMinusEntryEquiv w⁻¹).symm := by
    funext i
    obtain ⟨j, rfl⟩ := (weylMinusEntryEquiv w⁻¹).surjective i
    simp only [reindex, MeasurableEquiv.piCongrLeft_apply_apply, Function.comp_apply,
      Equiv.symm_apply_apply]
  have hcomp (Y : permutationInversions r w⁻¹ → Adeles K) :
      S g w (weylMinusInclusion w⁻¹ (e Y)) * simpleRootTwist ψ (weylMinusInclusion w⁻¹ (e Y)).val =
        borelIntertwiningIntegrand U w f g Y *
          ((ψ (-simpleRootEntrySum (weylInversionMatrix w Y)) : Circle) : ℂ) := by
    have hS : S g w (weylMinusInclusion w⁻¹ (e Y)) = borelIntertwiningIntegrand U w f g Y := by
      rw [borelIntertwiningIntegrand_eq_compatible U l hl, permGL_eq_permutation,
        ← map_inv, permutation_inv]
      change f (s (permutation r K w⁻¹) * l ((c.symm (reindex Y)).val) * g) = _
      rw [hidx]
      rfl
    have hval : (weylMinusInclusion w⁻¹ (e Y)).val =
        borelMatrixUpperUnipotent (weylInversionMatrix w Y) := by
      change (c.symm (reindex Y)).val = _
      rw [hidx]
      exact weylMinusPatternEquiv_symm_val w Y
    rw [hS, simpleRootTwist, hval, simpleRootEntrySum_borelMatrixUpperUnipotent]
  rw [← he.integral_comp']
  exact integral_congr_ae (Eventually.of_forall hcomp)

variable (habs : HasSummableBorelMajorants s f)

include hf habs in
omit [NumberField K] in
private theorem continuous_genuineEisensteinSeries_of_majorant [WeaklyLocallyCompactSpace E] :
    Continuous series := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨C, hC, hCx⟩ := exists_compact_mem_nhds x
  obtain ⟨b, hb, hbound⟩ := habs C hC
  have hc : ContinuousOn series C := continuousOn_tsum
    (fun γ => (hf.comp (continuous_const.mul continuous_id)).continuousOn) hb hbound
  exact (hc x (mem_of_mem_nhds hCx)).continuousAt hCx

include hμ hlc hlrat hfB habs in
private theorem borelWeylSection_periodization (g : E) :
    (∀ x ∈ D, series (l x.val * g) = ∑ w : W, ∑' q : WeylMinus K w⁻¹,
      S g w (weylMinusRational w⁻¹ K q * x)) ∧
    (∀ w : W, (∫⁻ x in D, ∑' q : WeylMinus K w⁻¹, ‖S g w (weylMinusRational w⁻¹ K q * x)‖ₑ
      ∂ν) ≠ ∞) := by
  obtain ⟨C, hC, hDC⟩ :=
    patternAdeleDomain_subset_compact K (fullUpperPattern (r := r)) fullUpperTransitive
  let orbit : N → E := fun x => l x.val * g
  have hc : Continuous orbit := (hlc.comp continuous_subtype_val).mul continuous_const
  obtain ⟨b, hb, hbound⟩ := habs (orbit '' C) (hC.image hc)
  let e : (Σ w : W, WeylMinus K w⁻¹) ≃ Q := borelPatternBruhatCosets
  have hnorm (x : N) (hx : x ∈ D) (w : W) (q : WeylMinus K w⁻¹) :
      ‖S g w (weylMinusRational w⁻¹ K q * x)‖ ≤ b (e ⟨w, q⟩) := by
    rw [← borelWeylSection_term_eq l f hlrat hfB]
    exact hbound _ _ ⟨x, hDC hx, rfl⟩
  constructor
  · intro x hx
    let F : (Σ w : W, WeylMinus K w⁻¹) → ℂ :=
      fun z => S g z.1 (weylMinusRational z.1⁻¹ K z.2 * x)
    have hF : Summable F :=
      (hb.comp_injective e.injective).of_norm_bounded fun z => hnorm x hx z.1 z.2
    have hsum : series (l x.val * g) = ∑' z, F z := by
      unfold genuineEisensteinSeries
      rw [← e.tsum_eq]
      exact tsum_congr fun z => borelWeylSection_term_eq l f hlrat hfB g z.1 z.2 x
    rw [hsum, hF.tsum_sigma, tsum_fintype]
  · intro w
    let m : WeylMinus K w⁻¹ → Q := fun q => e ⟨w, q⟩
    have hm : Function.Injective m := fun _ _ h =>
      sigma_mk_injective (β := fun w : W => WeylMinus K w⁻¹) (e.injective h)
    have hb' : Summable (fun q => b (m q)) := hb.comp_injective hm
    have hle : (∫⁻ x in D, ∑' q : WeylMinus K w⁻¹, ‖S g w (weylMinusRational w⁻¹ K q * x)‖ₑ ∂ν) ≤
        ∫⁻ _ in D, ∑' q, ENNReal.ofReal (b (m q)) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem
        (measurableSet_patternAdeleDomain K fullUpperPattern fullUpperTransitive)] with x hx
      exact ENNReal.tsum_le_tsum fun q => by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hnorm x hx w q)
    refine ne_of_lt (hle.trans_lt ?_)
    rw [lintegral_const, Measure.restrict_apply_univ, patternAdeleMeasure_domain K _ _ μ hμ,
      mul_one]
    exact hb'.tsum_ofReal_lt_top

variable [CompactSpace (AdeleQuotient K)] [WeaklyLocallyCompactSpace E]

include hf hμ hl hlc hlrat hfB habs in
/-- The Whittaker coefficient of an absolutely convergent Borel Eisenstein series, for a
nontrivial character `ψ` of `𝔸_K / K`, unfolds to the Jacquet integral of the section over the
long Weyl element: of the Bruhat cells only the cell of `w₀` contributes. The majorants are
uniform on compact sets. -/
theorem borelWhittakerCoefficient_genuineEisensteinSeries {n : ℕ} (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (hlp : ∀ x, p (l x) = x.val)
    (hfu : ∀ {a b : ℕ} (h : a + b = r) (Y : AdelicBlockUnipotent K a b) (e : E),
      f (U.lift h Y * e) = f e)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ a, ψ a ≠ 1) (g : E) :
    borelWhittakerCoefficient U ψ series g =
      ∫ Y, borelIntertwiningIntegrand U Fin.revPerm f g Y *
        ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Y)) : Circle) : ℂ)
        ∂(Measure.pi fun _ => μ) := by
  have hseri := continuous_genuineEisensteinSeries_of_majorant f hf habs
  have hrat (a : upperUnipotent r K) (x : E) :
      series (l (rationalUpperUnipotent a) * x) = series x := by
    rw [hlrat]
    exact genuineEisensteinSeries_rational_mul hfB a.val x
  obtain ⟨hperiod, hfin⟩ := borelWeylSection_periodization l f μ hμ hlc hlrat hfB habs g
  let T (w : W) (x : N) : ℂ := S g w x * simpleRootTwist ψ x.val
  have hTc (w : W) : Continuous (T w) :=
    (continuous_borelWeylSection l f hf hlc g w).mul
      ((continuous_simpleRootTwist hψ).comp continuous_subtype_val)
  have hTq (w : W) (q : WeylMinus K w⁻¹) (x : N) :
      T w (weylMinusRational w⁻¹ K q * x) =
        S g w (weylMinusRational w⁻¹ K q * x) * simpleRootTwist ψ x.val := by
    change S g w _ * simpleRootTwist ψ ((weylMinusRational w⁻¹ K q).val * x.val) = _
    rw [simpleRootTwist_mul, show simpleRootTwist ψ (weylMinusRational w⁻¹ K q).val = 1 from
      simpleRootTwist_rational hψK q.val, one_mul]
  have hfin' (w : W) : (∫⁻ x in D, ∑' q : WeylMinus K w⁻¹,
      ‖T w (weylMinusRational w⁻¹ K q * x)‖ₑ ∂ν) ≠ ∞ := by
    simpa only [T, enorm_mul, enorm_simpleRootTwist, mul_one] using hfin w
  have hU (w : W) := borelWeylUnfolding_twisted K w⁻¹ μ hμ (T w) (hTc w).measurable
    (fun h => simpleRootTwist ψ h.val)
    (fun h x => by
      change S g w (weylPlusInclusion w⁻¹ h * x) * simpleRootTwist ψ (h.val * x.val) =
        simpleRootTwist ψ h.val * (S g w x * simpleRootTwist ψ x.val)
      rw [borelWeylSection_plus_invariant U l f hl hn hcent hpow hlp hfu g w h x,
        simpleRootTwist_mul]
      ring)
    (fun q => simpleRootTwist_rational hψK q.val) (hfin' w)
  have hzero (w : W) (hw : w ≠ Fin.revPerm) :
      ∫ h in patternAdeleDomain K (weylPlusPattern w⁻¹) (weylPlusTransitive w⁻¹),
        simpleRootTwist ψ h.val
        ∂patternAdeleMeasure K (weylPlusPattern w⁻¹) (weylPlusTransitive w⁻¹) μ = 0 :=
    setIntegral_simpleRootTwist_weylPlus_eq_zero w⁻¹ μ hμ hψK hψ1
      (exists_simpleRoot_weylPlusPattern fun h => hw ((inv_eq_iff_eq_inv.mp h).trans rfl))
  have hone : ∫ h in patternAdeleDomain K (weylPlusPattern (Fin.revPerm : W)⁻¹)
        (weylPlusTransitive (Fin.revPerm : W)⁻¹), simpleRootTwist ψ h.val
        ∂patternAdeleMeasure K (weylPlusPattern (Fin.revPerm : W)⁻¹)
          (weylPlusTransitive (Fin.revPerm : W)⁻¹) μ = 1 :=
    setIntegral_simpleRootTwist_weylPlus_eq_one _ μ hμ ψ fun i j _ hp =>
      lt_asymm hp.1 (Fin.rev_lt_rev.mp (hp.2 : Fin.rev i < Fin.rev j))
  rw [borelWhittakerCoefficient_eq_patternIntegral U l ψ hψ hψK series μ hμ hlc hseri hl hlrat
    hrat g]
  let F (w : W) (x : N) : ℂ := ∑' q : WeylMinus K w⁻¹, T w (weylMinusRational w⁻¹ K q * x)
  have hI (w : W) : IntegrableOn (F w) D ν := by
    have : Countable K := numberField_countable K
    have : Countable (WeylMinus K w⁻¹) :=
      (unitriangularPatternEquiv (R := K) (weylMinusPattern w⁻¹)
        (weylMinusTransitive w⁻¹)).injective.countable
    have hm : Measurable (F w) := Measurable.tsum fun q =>
      ((hTc w).comp (continuous_const.mul continuous_id)).measurable
    refine ⟨hm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    exact (lintegral_mono fun _ => enorm_tsum_le_tsum_enorm).trans_lt
      (lt_top_iff_ne_top.mpr (hfin' w))
  calc
    _ = ∫ x in D, ∑ w : W, F w x ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem
        (measurableSet_patternAdeleDomain K fullUpperPattern fullUpperTransitive)] with x hx
      change series (l x.val * g) * simpleRootTwist ψ x.val = _
      rw [hperiod x hx, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← tsum_mul_right]
      exact tsum_congr fun q => (hTq w q x).symm
    _ = ∑ w : W, ∫ x in D, F w x ∂ν := integral_finsetSum _ fun w _ => hI w
    _ = ∑ w : W, (∫ h in patternAdeleDomain K (weylPlusPattern w⁻¹) (weylPlusTransitive w⁻¹),
          simpleRootTwist ψ h.val
          ∂patternAdeleMeasure K (weylPlusPattern w⁻¹) (weylPlusTransitive w⁻¹) μ) *
        ∫ y : WeylMinus (Adeles K) w⁻¹, T w (weylMinusInclusion w⁻¹ y)
          ∂patternAdeleMeasure K (weylMinusPattern w⁻¹) (weylMinusTransitive w⁻¹) μ :=
      Finset.sum_congr rfl fun w _ => hU w
    _ = ∫ y : WeylMinus (Adeles K) (Fin.revPerm : W)⁻¹,
          T Fin.revPerm (weylMinusInclusion (Fin.revPerm : W)⁻¹ y)
          ∂patternAdeleMeasure K (weylMinusPattern (Fin.revPerm : W)⁻¹)
            (weylMinusTransitive (Fin.revPerm : W)⁻¹) μ := by
      rw [Finset.sum_eq_single Fin.revPerm (fun w _ hw => by rw [hzero w hw, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), hone, one_mul]
    _ = _ := borelWeylSection_twisted_coordinate_integral U l f μ hμ hl ψ g Fin.revPerm

end Unfolding

end Langlands.KazhdanPatterson
