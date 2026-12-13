import Langlands.Covering.KazhdanPatterson.KPRankTwoDiscreteMomentStatement
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeUniquenessProof
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof
import Langlands.TraceFormula.BoundedCharacterSeparationProof
import Langlands.TraceFormula.HilbertSumIntertwinerDominationProof

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Automorphic Langlands.TraceFormula Langlands.Global

/-- Isobaric constituent recovery leaves at most one linear term. -/
theorem KPCommonLinearSpectrum.subsingleton {K : Type} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] {L : Type} (h : KPCommonLinearSpectrum K L) :
    Subsingleton L := by
  obtain ⟨D, s, hinj, ha, he⟩ := h
  exact ⟨fun l m => hinj (IsobaricData.eq_of_attached_sameEulerPolynomials_of_eulerConstituentRecovery
    Unramified.cuspidalSpectralRigidity.{0,0}.2.2 (ha l) (ha m) (he l m))⟩

/-- Spherical separation at the common outside system. -/
theorem KPDiscreteHeckeMoment.hasSum {W I : Type} {a : I → ℂ}
    (ha : KPDiscreteHeckeMoment W a) : HasSum a 0 := by
  classical
  obtain ⟨J, R, sr, alg, χ, b, heq, hj, hb, hc, h⟩ := ha
  let _ := sr
  let _ := alg
  cases isEmpty_or_nonempty I with
  | inl hI => exact hasSum_empty
  | inr hI =>
    let i₀ := Classical.choice hI
    let P (k : I ⊕ J) := ∀ w, χ k w = χ (.inl i₀) w
    have hs : Summable (Sum.elim a b) := by
      simpa only [Finset.prod_empty, mul_one] using (h ∅ (fun _ => 0)).summable
    have hz := boundedCharacterSeparation _ _ R χ (Sum.elim a b) hs hb hc h (.inl i₀)
    let e : I ≃ {k // P k} := Equiv.ofBijective (fun i => ⟨.inl i, heq i i₀⟩) (by
      constructor
      · exact fun _ _ h' => Sum.inl.inj (congrArg Subtype.val h')
      · rintro ⟨i | j, hi⟩
        · exact ⟨i, rfl⟩
        · obtain ⟨w, hw⟩ := hj j i₀
          exact (hw (hi w)).elim)
    exact (e.hasSum_iff (f := fun k => Sum.elim a b k.val)).mpr hz

private theorem positive_total {I : Type} (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    {z : ℂ} (hz : ‖z‖ = 1) {b : ℝ} (hb : 0 ≤ b)
    (h : HasSum (fun i => (a i : ℂ)) (z * b)) :
    (∀ i, a i ≤ b) ∧ (0 < b → z = 1) := by
  have hs : Summable a := by simpa using (Complex.hasSum_re h).summable
  have he : ((∑' i, a i : ℝ) : ℂ) = z * b := by rw [Complex.ofReal_tsum, h.tsum_eq]
  have he' : (∑' i, a i) = b := by
    simpa only [norm_mul, hz, one_mul, Complex.norm_real, Real.norm_of_nonneg hb,
      Real.norm_of_nonneg (tsum_nonneg ha)] using congrArg norm he
  refine ⟨fun i => (hs.le_tsum i (fun j _ => ha j)).trans_eq he', fun hpos => ?_⟩
  rw [he'] at he
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') (he.symm.trans (one_mul _).symm)

private theorem norm_eq_of_bound {G T H E κ ι : Type} [Group G] [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (σ : G →* (H →L[ℂ] H)) (π : G →* (E →L[ℂ] E))
    (v : T →ₗ[ℂ] lp (fun _ : κ => H) 2) (w : T →ₗ[ℂ] lp (fun _ : ι => E) 2)
    (hσ : ∀ g x, ‖σ g x‖ = ‖x‖) (hw : w ≠ 0)
    (htrans : ∀ g f, ∃ f', (∀ i, v f' i = σ g (v f i)) ∧ ∀ j, w f' j = π g (w f j))
    (he : ∀ A : H →L[ℂ] E, A ≠ 0 → (∀ g x, A (σ g x) = π g (A x)) → ∀ t, ‖w t‖ = ‖v t‖)
    (C : ℝ) (hb : ∀ t, ‖w t‖ ^ 2 ≤ C * ‖v t‖ ^ 2) : ∀ t, ‖w t‖ = ‖v t‖ := by
  by_contra hn
  apply hw
  refine LinearMap.ext fun t => lp.ext (funext fun j => ?_)
  let u : T →ₗ[ℂ] E :=
    { toFun f := w f j
      map_add' f g := by rw [map_add]; rfl
      map_smul' a f := by rw [map_smul]; rfl }
  have hu : u = 0 := by
    refine hilbertSumIntertwinerDomination G κ (fun _ => H) (fun _ => σ) (fun _ => hσ) E π
      (fun _ A hA => Classical.byContradiction fun hne => hn (he A hne hA)) T v u ?_ ⟨Real.sqrt C, fun f => ?_⟩
    · intro g f
      obtain ⟨f', hv, hw'⟩ := htrans g f
      exact ⟨f', hv, hw' j⟩
    · refine (lp.norm_apply_le_norm (by norm_num) (w f) j).trans ?_
      have hx := Real.sqrt_le_sqrt (hb f)
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul' _ (sq_nonneg _),
        Real.sqrt_sq (norm_nonneg _)] at hx
  exact congrArg (fun r : T →ₗ[ℂ] E => r t) hu

private theorem sum_left {I L : Type} [Unique L] {a : I ⊕ L → ℂ} (h : HasSum a 0) :
    HasSum (fun i => a (.inl i)) (-a (.inr default)) := by
  have hs := (h.summable.comp_injective Sum.inl_injective).hasSum
  have he := (HasSum.sum (f := a) hs (hasSum_unique (a ∘ Sum.inr))).unique h
  exact (eq_neg_of_add_eq_zero_left he) ▸ hs

private theorem cancel_factor {I : Type} (a : I → ℂ) (b c : ℂ) (hc : c ≠ 0)
    (h : HasSum (fun i => a i * c) (b * c)) : HasSum a b := by
  simpa only [mul_assoc, mul_inv_cancel₀ hc, mul_one] using h.mul_right c⁻¹

private theorem exists_apply_ne_zero {T E : Type} [AddCommGroup T] [Module ℂ T]
    [AddCommGroup E] [Module ℂ E] {u : T →ₗ[ℂ] E} (hu : u ≠ 0) : ∃ t, u t ≠ 0 := by
  by_contra! h
  exact hu (LinearMap.ext h)

set_option maxHeartbeats 1200000 in
/-- Positive integral tests detect a linear term and force its phase, the label,
and the norms of the infinite factors. No sum over labels is needed. -/
theorem KPDiscreteSquareComparison.hasSum {W I L F : Type} [Subsingleton L]
    {p : F → I ⊕ L → ℂ} (h : KPDiscreteSquareComparison W I L F p) (i₀ : I)
    (hp : ∀ i, ∃ (f : F) (a : I ⊕ L → ℕ), a (.inl i) ≠ 0 ∧ ∀ k, p f k = (a k : ℂ)) :
    ∃ l, ∀ f, HasSum (fun i => p f (.inl i)) (p f (.inr l)) := by
  classical
  obtain ⟨G, gG, T, aT, mT, H, nH, iH, cH, σ, κ, u, d, z, hσ, ht, hu, he, hz, hm⟩ := h
  let _ := gG
  let _ := aT
  let _ := mT
  let _ := nH
  let _ := iH
  let _ := cH
  have hd (i : I) : ∃ l, d (.inr l) = d (.inl i) := by
    by_contra! hn
    obtain ⟨f, a, hai, ha⟩ := hp i
    obtain ⟨t, hti⟩ := exists_apply_ne_zero (hu i)
    have hs := (hm (d (.inl i)) f t).hasSum
    let b (k : I ⊕ L) : ℝ := if d k = d (.inl i) then (a k : ℝ) * ‖u k t‖ ^ 2 else 0
    have hb : HasSum (fun k => (b k : ℂ)) (1 * (↑(0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero, mul_zero]
      apply hs.congr_fun
      rintro (j | l)
      · simp [b, ha, apply_ite Complex.ofReal]
      · simp [b, hn]
    have hi := (positive_total b (fun k => by unfold b; split <;> positivity)
      norm_one le_rfl hb).1 (.inl i)
    simp only [b, ite_true] at hi
    exact (not_lt_of_ge hi) (by positivity)
  obtain ⟨l₀, -⟩ := hd i₀
  let : Unique L := ⟨⟨l₀⟩, fun _ => Subsingleton.elim _ _⟩
  have hd' (k : I ⊕ L) : d k = d (.inr default) := by
    cases k with
    | inl i =>
      obtain ⟨l, hl⟩ := hd i
      rwa [← Subsingleton.elim l (default : L), eq_comm]
    | inr l => rw [Subsingleton.elim l (default : L)]
  have hs (f : F) (t : T) : HasSum (fun i => p f (.inl i) * (‖u (.inl i) t‖ ^ 2 : ℝ))
      (z default * p f (.inr default) * (‖u (.inr default) t‖ ^ 2 : ℝ)) := by
    simpa only [hd', ite_true, Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul, neg_neg]
      using sum_left (hm (d (.inr default)) f t).hasSum
  have hnorm (i : I) : z default = 1 ∧ ∀ t, ‖u (.inl i) t‖ = ‖u (.inr default) t‖ := by
    obtain ⟨f, a, hai, ha⟩ := hp i
    let b (k : I ⊕ L) (t : T) : ℝ := (a k : ℝ) * ‖u k t‖ ^ 2
    have hb (t : T) : HasSum (fun j => (b (.inl j) t : ℂ)) (z default * b (.inr default) t) := by
      simpa only [b, ha, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc] using hs f t
    have hpos (t : T) := positive_total (fun j => b (.inl j) t) (fun j => by unfold b; positivity)
      (hz default) (by unfold b; positivity) (hb t)
    obtain ⟨t, hti⟩ := exists_apply_ne_zero (hu i)
    refine ⟨(hpos t).2 (lt_of_lt_of_le (by unfold b; positivity) ((hpos t).1 i)), ?_⟩
    refine norm_eq_of_bound _ _ _ _ (hσ (.inr default)) (hu i) ?_ (he i default)
      (a (.inr default)) (fun s => ?_)
    · intro g f'
      obtain ⟨f'', hh⟩ := ht g f'
      exact ⟨f'', hh _, hh _⟩
    · have h1 : (1 : ℝ) ≤ a (.inl i) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hai
      exact (le_mul_of_one_le_left (sq_nonneg _) h1).trans ((hpos s).1 i)
  obtain ⟨t, hti⟩ := exists_apply_ne_zero (hu i₀)
  have hn : ‖u (.inr default) t‖ ≠ 0 := by
    rw [← (hnorm i₀).2]
    exact norm_ne_zero_iff.mpr hti
  refine ⟨default, fun f => ?_⟩
  have hh := hs f t
  simp_rw [fun i => (hnorm i).2 t, (hnorm i₀).1, one_mul] at hh
  have hn' : (↑(‖u (.inr default) t‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hn)
  exact cancel_factor _ _ _ hn' hh

end Langlands.KazhdanPatterson
