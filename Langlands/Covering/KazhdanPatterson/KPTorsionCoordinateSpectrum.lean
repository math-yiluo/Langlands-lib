import Langlands.Covering.KazhdanPatterson.KPTorsionCoordinateWeyl

/-! # Characteristic polynomials and negative root evaluations in torsion coordinates -/

noncomputable section

namespace Langlands.KazhdanPatterson.BlockStar

open GeneralLinear (scalar)
open Filter BaseChange _root_.Matrix _root_.Polynomial Classical
open scoped _root_.Topology

variable {F E : Type} [Field F] [NormedField E] [IsUltrametricDist E]

private theorem norm_root_of_limit {a x : E} {q : ℕ → ℕ} {m : ℕ}
    (hq : ∀ j, 0 < q j) (hm : 0 < m) (hx : x ^ m = 1)
    (ha : Tendsto (fun j => a ^ q j) atTop (𝓝 x)) : ‖a‖ = 1 := by
  let v := NormedField.valuation (K := E)
  have hv : v x = 1 := (pow_eq_one_iff_of_nonneg (zero_le : 0 ≤ v x) hm.ne').mp
    (by rw [← map_pow, hx, map_one])
  have ht : Tendsto (fun j => ‖x - a ^ q j‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := x)).sub ha).norm
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))).exists
  have hjv : v (x - a ^ q j) < 1 := hj
  have he := v.map_sub_eq_of_lt_left (x := x) (y := x - a ^ q j) (hjv.trans_eq hv.symm)
  rw [sub_sub_cancel, hv, map_pow] at he
  exact congrArg NNReal.toReal ((pow_eq_one_iff_of_nonneg (zero_le : 0 ≤ v a) (hq j).ne').mp he)

variable [IsAlgClosed E] [Algebra F E]

/-- Factorization, coprimality within each coordinate and absolute values at roots
and their negatives for a common even sequence of powers. -/
def TorsionCoordinateSpectrum (F E : Type) [Field F] [NormedField E] [IsUltrametricDist E]
    [IsAlgClosed E] [Algebra F E] (r : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (L : ι → Type) [∀ i, Field (L i)] [∀ i, Algebra F (L i)]
    [∀ i, FiniteDimensional F (L i)] [∀ i, Algebra.IsSeparable F (L i)]
    [∀ i, TopologicalSpace (L i)] [∀ i, IsTopologicalRing (L i)]
    (d : ι → ℕ) (e : (Fin r → F) ≃ₗ[F] ∀ i, Fin (d i) → L i)
    (g : GeneralLinear r F) (B : ∀ i, GeneralLinear (d i) (L i)) (x : ∀ i, (L i)ˣ),
    (∀ v i, e (g.val *ᵥ v) i = (B i).val *ᵥ e v i) →
    Function.Surjective (aeval (fun i => (x i : L i)) : F[X] →ₐ[F] (∀ i, L i)) →
    (∀ i (σ : L i →ₐ[F] E), Continuous σ.toRingHom) →
    ∀ (m : ℕ), 0 < m → ‖(m : E)‖ = 1 → (∀ i, x i ^ m = 1) →
    ∀ (q : ℕ → ℕ), (∀ j, 0 < q j) → (∀ j, Even (q j)) →
    (∀ i, Tendsto (fun j => B i ^ q j) atTop (𝓝 (scalar (x i)))) →
    let P := g.val.charpoly.map (algebraMap F E)
    let Q := fun i (σ : L i →ₐ[F] E) => (B i).val.charpoly.map σ.toRingHom
    P = (∏ i, ∏ σ : L i →ₐ[F] E, Q i σ) ∧
    (∀ i σ τ, σ ≠ τ → IsCoprime (Q i σ) (Q i τ)) ∧
    ∀ i σ a, (Q i σ).IsRoot a → ‖a‖ = 1 ∧ ‖P.eval (-a)‖ = ‖(Q i σ).eval (-a)‖

set_option maxHeartbeats 800000 in
theorem torsionCoordinateSpectrum {r : ℕ} : TorsionCoordinateSpectrum F E r := by
  intro ι _ L _ _ _ _ _ _ d e g B x he hx hc m hm hmE hxm q hq hqe hlim P Q
  let J := Σ i, L i →ₐ[F] E
  let R (p : J) := Q p.1 p.2
  let z (p : J) := p.2 (x p.1)
  have hz : Function.Injective z := embeddings_separated_by_generator _ hx
  have hpow (p : J) : z p ^ m = 1 := by
    unfold z
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hxm, Units.val_one, map_one]
  have hr (p : J) {a} (ha : (R p).IsRoot a) : Tendsto (fun j => a ^ q j) atTop (𝓝 (z p)) :=
    tendsto_root_powers_of_scalar_limit _ (hc p.1 p.2) (hlim p.1) ha
  have hcop (p t : J) (h : p ≠ t) : IsCoprime (R p) (R t) := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed E E]
    intro a
    change (R p).eval a ≠ 0 ∨ (R t).eval a ≠ 0
    by_contra! h0
    exact h (hz (tendsto_nhds_unique (hr p h0.1) (hr t h0.2)))
  have hmon (p : J) : (R p).Monic := (B p.1).val.charpoly_monic.map _
  have hcard : (∑ p : J, d p.1) = r := by
    have h := e.finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Module.finrank_pi_fintype] at h
    rw [Fintype.sum_sigma]
    simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      AlgHom.card, Fintype.card_fin, smul_eq_mul, Nat.mul_comm] using h.symm
  have hdvd (i : ι) (σ : L i →ₐ[F] E) : Q i σ ∣ P := by
    let π : (Fin r → F) →ₗ[F] (Fin (d i) → L i) := (LinearMap.proj i).comp e.toLinearMap
    have hπ : Function.Surjective π := by
      intro y
      refine ⟨e.symm (Pi.single i y), ?_⟩
      change e (e.symm _) i = y
      rw [e.apply_symm_apply, Pi.single_eq_same]
    have hd := scalarCoordinateCharpoly r (d i) g.val (B i).val π hπ (fun w => he w i)
    have hσ : σ.toRingHom.comp (algebraMap F (L i)) = algebraMap F E := σ.comp_algebraMap
    simpa only [Polynomial.map_map, hσ] using Polynomial.map_dvd σ.toRingHom hd
  have hP : P = ∏ p : J, R p := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun p _ => hmon p)
      (g.val.charpoly_monic.map _) (Fintype.prod_dvd_of_coprime hcop fun p => hdvd p.1 p.2) ?_)
    rw [natDegree_prod_of_monic _ _ (fun p _ => hmon p)]
    simp only [P, R, Q, natDegree_map, charpoly_natDegree_eq_dim, Fintype.card_fin, hcard, le_refl]
  refine ⟨hP.trans (Fintype.prod_sigma R), fun i σ τ h => hcop ⟨i, σ⟩ ⟨i, τ⟩ (fun hst => h (eq_of_heq (Sigma.mk.inj hst).2)), ?_⟩
  intro i σ a ha
  let p : J := ⟨i, σ⟩
  have ha' := hr p ha
  have hneg : Tendsto (fun j => (-a) ^ q j) atTop (𝓝 (z p)) := by
    simpa only [fun j => (hqe j).neg_pow a] using ha'
  refine ⟨norm_root_of_limit hq hm (hpow p) ha', ?_⟩
  rw [hP, eval_prod, norm_prod, Finset.prod_eq_single p]
  · intro t _ hne
    rw [(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (hmon t)]
    change (normHom : E →*₀ ℝ) _ = _
    rw [_root_.map_multiset_prod]
    refine Multiset.prod_eq_one fun u hu => ?_
    obtain ⟨c, hc1, rfl⟩ := Multiset.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hc1
    change ‖-a - b‖ = 1
    have hb' := hr t ((mem_roots (hmon t).ne_zero).mp hb)
    have hn := norm_root_of_limit hq hm (hpow t) hb'
    have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
    have hs := kpTorsionRootSeparation (E := E) q m (-a) b _ _ hq hm hmE (hpow p) (hpow t)
      (hz.ne hne.symm) hneg hb'
    rw [show -a - b = -((1 - -a / b) * b) by field_simp; ring, norm_neg, norm_mul, hs, hn, one_mul]
  · simp

end Langlands.KazhdanPatterson.BlockStar
