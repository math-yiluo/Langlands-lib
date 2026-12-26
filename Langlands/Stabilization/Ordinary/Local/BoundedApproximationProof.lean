import Langlands.Stabilization.Ordinary.Local.BoundedApproximation
import Langlands.Stabilization.Ordinary.Local.PrimitiveTranslateProof
import Langlands.Global.AdelicFunctoriality.LocalDegree
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Multiplicative approximation by simultaneous translates -/

open Langlands.Global Langlands.Global.IdeleDensity Filter Topology
open Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension (SplitsCompletelyAt)
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

namespace BoundedApproximation

variable {K : Type u} [Field K] [NumberField K]

/-- Shrinking the approximation set imposes new unit conditions. These are open
at the components set to one when extending a local target. -/
private theorem shrink {S T : Finset (FinitePlace K)} (hST : S ⊆ T)
    {U : Set (FinitePlace K)} (h : Dense (boundedDiagonal T U)) :
    Dense (boundedDiagonal S U) := by
  classical
  let f : LocalUnits T → LocalUnits S := fun z => (z.1, fun v => z.2 ⟨v, hST v.property⟩)
  have hf : Continuous f := continuous_fst.prodMk (continuous_pi fun v =>
    (continuous_apply (⟨v, hST v.property⟩ : T)).comp continuous_snd)
  let O : Set (LocalUnits T) := ⋂ v : T, ⋂ _ : v.val ∉ S,
    {z | z.2 v ∈ (v.val.adicCompletionIntegers K).units}
  have ho : IsOpen O := by
    refine isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun _ => ?_
    have hu : IsOpen ((v.val.adicCompletionIntegers K).units : Set (FiniteCompletion K v.val)ˣ) :=
      Submonoid.isOpen_units (Valued.isOpen_valuationSubring _)
    exact hu.preimage ((continuous_apply v).comp continuous_snd)
  have hsub : f '' (O ∩ boundedDiagonal T U) ⊆ boundedDiagonal S U := by
    rintro _ ⟨_, ⟨hz, a, ha, rfl⟩, rfl⟩
    refine ⟨a, ?_, rfl⟩
    intro v hv hu
    by_cases hvT : v ∈ T
    · exact Set.mem_iInter.mp (Set.mem_iInter.mp hz ⟨v, hvT⟩) hv
    · exact ha v hvT hu
  intro x
  let z : LocalUnits T := (x.1, fun v => if hv : v.val ∈ S then x.2 ⟨v, hv⟩ else 1)
  have hz : z ∈ O := by
    refine Set.mem_iInter.mpr fun v => Set.mem_iInter.mpr fun hv => ?_
    change z.2 v ∈ (v.val.adicCompletionIntegers K).units
    simpa only [z, dite_eq_right hv] using (v.val.adicCompletionIntegers K).units.one_mem
  refine closure_mono hsub (image_closure_subset_closure_image hf
    ⟨z, h.open_subset_closure_inter ho hz, Prod.ext rfl ?_⟩)
  funext v
  simp only [f, z, dite_eq_left v.property]

private def p (v : FinitePlace K) := ringChar (𝓞 K ⧸ v.asIdeal)

private theorem prime (v : FinitePlace K) : (p v).Prime := by
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  exact CharP.char_is_prime (𝓞 K ⧸ v.asIdeal) _

omit [NumberField K] in
private theorem mem_iff (v : FinitePlace K) (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ p v ∣ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact CharP.cast_eq_zero_iff (𝓞 K ⧸ v.asIdeal) _ _

private theorem enlarge (S : Finset (FinitePlace K)) :
    ∃ (T : Finset (FinitePlace K)) (m : ℕ), S ⊆ T ∧ ∀ v, v ∈ T ↔ p v ∣ m := by
  let m := ∏ v ∈ S, p v
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => (prime v).ne_zero
  have h : Ideal.span {(m : 𝓞 K)} ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast hm
  let T := (Ideal.finite_factors h).toFinset
  have ht (v : FinitePlace K) : v ∈ T ↔ p v ∣ m := by
    unfold T
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred,
      Ideal.dvd_span_singleton, mem_iff]
  exact ⟨T, m, fun v hv => (ht v).mpr (Finset.dvd_prod_of_mem p hv), ht⟩

/-- The denominator kills the finitely many exceptions away from the numerator. -/
private theorem denominator (m : ℕ) {P : FinitePlace K → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∃ n : ℕ, m < n ∧ m.Coprime n ∧ ∀ v, ¬p v ∣ m → ¬p v ∣ n → P v := by
  classical
  let D := (eventually_cofinite.mp h).toFinset.filter (fun v => ¬p v ∣ m)
  let d := ∏ v ∈ D, p v
  have hd : 0 < d := Finset.prod_pos fun v _ => (prime v).pos
  have hc : m.Coprime d := Nat.Coprime.prod_right fun v hv =>
    ((prime v).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hv).2).symm
  refine ⟨(m + 1) * d, (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_right _ hd),
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).mul_right hc, ?_⟩
  intro v hm hn
  by_contra hv
  have hvD : v ∈ D := Finset.mem_filter.mpr ⟨by rw [Set.Finite.mem_toFinset]; exact hv, hm⟩
  exact hn (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem p hvD) _)

private def shift (m n k : ℕ) (z : 𝓞 K) : 𝓞 K := (n : 𝓞 K) ^ k * z + (m : 𝓞 K) ^ k

private def ratio (x y : 𝓞 K) (m n k : ℕ) : K :=
  (shift m n k x : K) / (shift m n k y : K)

open scoped Classical in
private def liftUnit (z : K) : Kˣ := if h : z = 0 then 1 else Units.mk0 z h

omit [NumberField K] in
private theorem lift_val {z : K} (hz : z ≠ 0) : (liftUnit z : K) = z := by
  simp only [liftUnit, dite_eq_right hz, Units.val_mk0]

private theorem integral (v : FinitePlace K) (x y : 𝓞 K) (m n k : ℕ)
    (hx : shift m n k x ∉ v.asIdeal) (hy : shift m n k y ∉ v.asIdeal) :
    finiteIdeleProjection K v (diagonalUnits K (liftUnit (ratio x y m n k))) ∈
      (v.adicCompletionIntegers K).units := by
  have hv : v.valuation K (ratio x y m n k) = 1 := by
    rw [ratio, map_div₀, (v.valuation_eq_one_iff_notMem (K := K)).mpr hx,
      (v.valuation_eq_one_iff_notMem (K := K)).mpr hy, div_one]
  rw [IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
  refine (v.valuedAdicCompletion_eq_valuation' (liftUnit (ratio x y m n k) : K)).trans ?_
  rw [lift_val, hv]
  intro he
  rw [he, map_zero] at hv
  exact zero_ne_one hv

private theorem avoids (v : FinitePlace K) (x y : 𝓞 K) {m n k : ℕ} (hk : 0 < k)
    (hm : ¬p v ∣ m) (hn : ¬p v ∣ n → ∀ a b : ℤ, (b : 𝓞 K) ∉ v.asIdeal →
      (b : 𝓞 K) * x + a ∉ v.asIdeal ∧ (b : 𝓞 K) * y + a ∉ v.asIdeal) :
    shift m n k x ∉ v.asIdeal ∧ shift m n k y ∉ v.asIdeal := by
  by_cases h : p v ∣ n
  · have h' : (n : 𝓞 K) ^ k ∈ v.asIdeal :=
      Ideal.pow_mem_of_mem _ ((mem_iff v n).mpr h) _ hk
    have H (z : 𝓞 K) : shift m n k z ∉ v.asIdeal := by
      intro hz
      have hd := v.asIdeal.sub_mem hz (Ideal.mul_mem_right z _ h')
      rw [shift, add_sub_cancel_left, ← Nat.cast_pow, mem_iff] at hd
      exact hm ((prime v).dvd_of_dvd_pow hd)
    exact ⟨H x, H y⟩
  · have h' : (n : 𝓞 K) ^ k ∉ v.asIdeal := by
      rw [← Nat.cast_pow, mem_iff]
      exact fun hd => h ((prime v).dvd_of_dvd_pow hd)
    simpa only [shift, Int.cast_pow, Int.cast_natCast] using
      hn h ((m : ℤ) ^ k) ((n : ℤ) ^ k) (by simpa only [Int.cast_pow, Int.cast_natCast])

omit [NumberField K] in
private theorem component_limit {L : Type*} [NormedField L] (f : K →+* L)
    (a : Kˣ) (x y : 𝓞 K) (hy : y ≠ 0) (hx : (x : K) = (a : K) * (y : K))
    {m n : ℕ} (h : ‖(m : L)‖ < ‖(n : L)‖) :
    Tendsto (fun k => Units.map f.toMonoidHom (liftUnit (ratio x y m n k)))
      atTop (𝓝 (Units.map f.toMonoidHom a)) := by
  have hn := (norm_nonneg _).trans_lt h
  have hd := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (show ‖(m : L) / n‖ < 1 by rw [norm_div, div_lt_one hn]; exact h)
  have ha (z : 𝓞 K) : Tendsto (fun k => f z + ((m : L) / n) ^ k) atTop (𝓝 (f z)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := f (z : K))).add hd
  have hy' : f (y : K) ≠ 0 := (map_ne_zero f).mpr (by exact_mod_cast hy)
  have ht : Tendsto (fun k => f (ratio x y m n k)) atTop (𝓝 (f (a : K))) := by
    have ht' := (ha x).div (ha y) hy'
    rw [show f (x : K) / f (y : K) = f (a : K) by rw [hx, map_mul, mul_div_cancel_right₀ _ hy']] at ht'
    refine ht'.congr' (Eventually.of_forall fun k => ?_)
    have hk := pow_ne_zero k (norm_pos_iff.mp hn)
    simp only [ratio, shift, map_div₀, map_add, map_mul, map_pow, map_natCast,
      div_pow, Pi.div_apply]
    rw [← div_div_div_cancel_right₀ hk ((n : L) ^ k * f x + (m : L) ^ k),
      add_div _ _ ((n : L) ^ k), add_div _ _ ((n : L) ^ k),
      mul_div_cancel_left₀ _ hk, mul_div_cancel_left₀ _ hk]
  rw [Units.isEmbedding_val₀.tendsto_nhds_iff]
  refine ht.congr' ?_
  filter_upwards [ht.eventually_ne ((map_ne_zero f).mpr a.ne_zero)] with k hk
  exact congrArg f (lift_val (z := ratio x y m n k) (fun he =>
    hk ((congrArg f he).trans (map_zero f)))).symm

omit [NumberField K] in
private theorem norm_inf (v : InfinitePlace K) (n : ℕ) :
    ‖(n : InfiniteCompletion K v)‖ = (n : ℝ) := by
  rw [← map_natCast (algebraMap K (InfiniteCompletion K v))]
  refine (NumberField.InfinitePlace.Completion.norm_coe v ((WithAbs.equiv v.1).symm (n : K))).trans ?_
  rw [RingEquiv.apply_symm_apply, ← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem norm_fin (v : FinitePlace K) {m n : ℕ} (hm : p v ∣ m) (hc : m.Coprime n) :
    ‖(m : FiniteCompletion K v)‖ < ‖(n : FiniteCompletion K v)‖ := by
  have hn := (prime v).coprime_iff_not_dvd.mp (hc.of_dvd_left hm)
  have h₁ := (NumberField.FinitePlace.norm_lt_one_iff_mem K v m).mpr ((mem_iff v m).mpr hm)
  have h₂ := (NumberField.FinitePlace.norm_eq_one_iff_notMem K v n).mpr ((mem_iff v n).not.mpr hn)
  simpa only [map_natCast] using h₁.trans_eq h₂.symm

private theorem dense {S : Finset (FinitePlace K)} {U : Set (FinitePlace K)}
    (hU : ∀ᶠ v : FinitePlace K in cofinite, v.asIdeal.absNorm.Prime → v ∈ U) :
    Dense (boundedDiagonal S U) := by
  obtain ⟨T, m, hST, hT⟩ := enlarge S
  apply shrink hST
  intro z
  refine (isClosed_closure.closure_subset_iff.mpr ?_) (denseRange_localDiagonal T z)
  rintro _ ⟨a, rfl⟩
  obtain ⟨x, y, hy, hx, ht⟩ := primitiveTranslate K a
  obtain ⟨n, hmn, hc, hn⟩ := denominator m (hU.and ht)
  let b : ℕ → Kˣ := fun k => liftUnit (ratio x y m n k)
  have hl : Tendsto (fun k => localDiagonal T (b k)) atTop (𝓝 (localDiagonal T a)) := by
    unfold localDiagonal
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun v => ?_)
      (tendsto_pi_nhds.mpr fun v => ?_)
    · refine component_limit (algebraMap K (InfiniteCompletion K v)) a x y hy hx
        (m := m) (n := n) ?_
      rw [norm_inf, norm_inf]
      exact_mod_cast hmn
    · exact component_limit (algebraMap K (FiniteCompletion K v.val)) a x y hy hx
        (norm_fin v.val ((hT v.val).mp v.property) hc)
  refine mem_closure_of_tendsto hl ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  refine ⟨b k, ?_, rfl⟩
  intro v hv hvU
  have hm := (hT v).not.mp hv
  have h := avoids (n := n) v x y hk hm fun h =>
    (hn v hm h).2 (fun hp => hvU ((hn v hm h).1 hp))
  exact integral v x y m n k h.1 h.2

/-- A cofinite condition on the lower finite places pulls back to a cofinite condition. -/
private theorem above {E : Type v} [Field E] [NumberField E] [Algebra E K]
    {P : FinitePlace E → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ v : FinitePlace K in cofinite, P (v.under (𝓞 E)) := by
  classical
  let B := (eventually_cofinite.mp h).toFinset
  let D := B.biUnion fun w => Finset.univ.image (fun v : FinitePlacesAbove K w => v.val)
  apply eventually_cofinite.mpr
  refine (Finset.finite_toSet D).subset ?_
  intro v hv
  have hw : v.under (𝓞 E) ∈ B := by
    unfold B
    rw [Set.Finite.mem_toFinset]
    exact hv
  exact Finset.mem_biUnion.mpr ⟨_, hw, Finset.mem_image.mpr
    ⟨⟨v, ⟨rfl⟩⟩, Finset.mem_univ _, rfl⟩⟩

private theorem below {E : Type v} [Field E] [NumberField E] [Algebra E K]
    (v : FinitePlace K) (hv : v.asIdeal.absNorm.Prime) :
    (v.under (𝓞 E)).asIdeal.absNorm.Prime := by
  have : v.asIdeal.LiesOver (v.under (𝓞 E)).asIdeal := ⟨rfl⟩
  have hp := Nat.prime_iff.mp hv
  rw [← Ideal.absNorm_pow_inertiaDeg (v.under (𝓞 E)).asIdeal v.asIdeal] at hp
  exact Nat.prime_iff.mpr (prime_pow_iff.mp hp).1

/-- With finite exclusions in both fields, almost every prime of prime norm lies over
a completely split place of a Galois subextension. -/
theorem splitPlaces {E : Type v} [Field E] [NumberField E]
    {F : Type w} [Field F] [NumberField F] [Algebra F E] [IsGalois F E]
    (V : Finset (FinitePlace F)) (B : Finset (FinitePlace E)) :
    ∀ᶠ v : FinitePlace E in cofinite, v.asIdeal.absNorm.Prime → v ∉ B ∧
      v.under (𝓞 F) ∉ V ∧ SplitsCompletelyAt (N := E) (v.under (𝓞 F)) := by
  have hv : ∀ᶠ v : FinitePlace F in cofinite, v ∉ V := (Finset.finite_toSet V).eventually_cofinite_notMem
  have hr : ∀ᶠ v : FinitePlace E in cofinite, v.asIdeal.ramificationIdx (𝓞 F) = 1 :=
    eventually_cofinite.mpr (AdelicFunctoriality.finite_setOf_ramificationIdx_ne_one F E)
  filter_upwards [(Finset.finite_toSet B).eventually_cofinite_notMem, above (K := E) hv,
    hr] with v hb hv he
  intro hn
  refine ⟨hb, hv, ?_⟩
  let u := v.under (𝓞 F)
  have : v.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have hf : v.asIdeal.inertiaDeg (𝓞 F) = 1 := by
    have h' := Nat.prime_iff.mp hn
    rw [← Ideal.absNorm_pow_inertiaDeg u.asIdeal v.asIdeal] at h'
    exact (prime_pow_iff.mp h').2
  intro q hq
  rw [localDegree_eq u q,
    Ideal.ramificationIdx_eq_of_isGaloisGroup u.asIdeal q.asIdeal v.asIdeal (E ≃ₐ[F] E),
    Ideal.inertiaDeg_eq_of_isGaloisGroup u.asIdeal q.asIdeal v.asIdeal (E ≃ₐ[F] E),
    he, hf, one_mul]

end BoundedApproximation

open BoundedApproximation in
/-- Weak approximation with boundedness off degree-one places or above nonsplit places. -/
theorem boundedApproximation : BoundedApproximationStatement.{u,v,w} := by
  intro K _ _ S
  refine ⟨fun _ h => dense h, ?_⟩
  intro E _ _ _ F _ _ _ _ V B
  apply dense
  filter_upwards [above (K := K) (splitPlaces V B)] with v hv
  exact fun hp => hv (below v hp)

end Langlands.Stabilization.Ordinary.Local
