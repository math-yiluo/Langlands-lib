import Langlands.Endoscopy.Rigid.Global.GlobalFreeCharacters
import Langlands.Endoscopy.Rigid.Global.GlobalDegreeGrowth
import Mathlib.Data.Finset.Sum

/-! # Eventual vanishing of crossed homomorphisms into the character modules

A cochain proof of the degree-one consequence of Lemmas 3.4.2–3.4.4 of
Kaletha, *Global rigid inner forms*. The primitive in unrestricted matrix
coordinates is corrected by a constant at each infinite place before the
local degrees at the finite places are increased.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField IsDedekindDomain Galois
open scoped BigOperators

universe u

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i : Index F}

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "QZ" => AddCircle (1 : ℚ)

private theorem cocycle_zero_at_one {z : Γ → M ι i}
    (hz : ∀ σ τ, z (σ * τ) = z σ + σ • z τ) : z 1 = 0 := by
  have h := hz 1 1
  rw [one_mul, one_smul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private theorem exists_matrix_primitive (z : Γ → M ι i)
    (hz : ∀ σ τ, z (σ * τ) = z σ + σ • z τ)
    (hkill : ∀ σ ∈ i.level.subgroup, z σ = 0) :
    ∃ b : Place F → i.level.Quot → QZ,
      (∀ σ v θ, (z σ).val v θ = b v (σ⁻¹ • θ) - b v θ) ∧
      (∀ v ∉ i.places, ∀ θ, b v θ = 0) ∧
      (∀ v θ, (i.level.order : ℕ) • b v θ = 0) ∧
      (∀ θ, ∑ v ∈ i.places, b v θ = 0) ∧
      ∀ v, (∀ σ θ, (z σ).val v θ = 0) → ∀ θ, b v θ = 0 := by
  choose s hs using (QuotientGroup.mk_surjective (s := (i.level.subgroup : Subgroup Γ)))
  have hconst (a b : Γ) (h : (a : i.level.Quot) = (b : i.level.Quot)) : z a = z b := by
    have hmem : a⁻¹ * b ∈ i.level.subgroup := QuotientGroup.eq.mp h
    have e := hz a (a⁻¹ * b)
    rwa [mul_inv_cancel_left, hkill _ hmem, smul_zero, add_zero, eq_comm] at e
  let b (v : Place F) (θ : i.level.Quot) := -(z (s θ)).val v θ
  refine ⟨b, ?_, fun v hv θ => by simp [b, (z (s θ)).property.1 v hv θ],
    fun v θ => by rw [show b v θ = -(z (s θ)).val v θ from rfl, smul_neg,
      (z (s θ)).property.2.1, neg_zero], ?_, fun v hv θ => by simp only [b, hv, neg_zero]⟩
  · intro σ v θ
    have e : (s θ : i.level.Quot) = ((σ * s (σ⁻¹ • θ) : Γ) : i.level.Quot) := by
      rw [QuotientGroup.mk_mul, hs, hs, ← smul_quot_eq_mul, smul_inv_smul]
    have h := congrArg (fun x : M ι i => x.val v θ)
      ((hconst _ _ e).trans (hz σ (s (σ⁻¹ • θ))))
    change (z (s θ)).val v θ = (z σ).val v θ + (z (s (σ⁻¹ • θ))).val v (σ⁻¹ • θ) at h
    dsimp only [b]
    rw [h]
    abel
  · intro θ
    simp only [b, Finset.sum_neg_distrib, (z (s θ)).property.2.2.2, neg_zero]

private theorem exists_character_primitive_of_vanishing (z : Γ → M ι i)
    (hz : ∀ σ τ, z (σ * τ) = z σ + σ • z τ)
    (hkill : ∀ σ ∈ i.level.subgroup, z σ = 0)
    {v₀ : HeightOneSpectrum (𝓞 F)} (hv₀ : (.inr v₀ : Place F) ∈ i.places) :
    ∃ (j : Index F) (h : i ≤ j) (p : M ι j), ∀ σ, inflate ι h (z σ) = σ • p - p := by
  classical
  obtain ⟨b, hd, hsupport, htors, hsum, hzero⟩ := exists_matrix_primitive z hz hkill
  let sumAt (v : Place F) (θ : i.level.Quot) := ∑ τ : (i.atPlace ι v).Quot, b v (θ * i.incl ι v τ)
  have htrace (v : Place F) (θ : i.level.Quot) : sumAt v θ = sumAt v 1 := by
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective θ
    have he := (z σ).property.2.2.1 v (σ : i.level.Quot)
    have hs : σ⁻¹ • (σ : i.level.Quot) = 1 := by simp [smul_quot_eq_mul]
    simp only [hd, smul_mul_quot, hs, one_mul, Finset.sum_sub_distrib] at he
    simpa only [sumAt, one_mul] using (sub_eq_zero.mp he).symm
  have htrace_tors (v : Place F) : (i.level.order : ℕ) • sumAt v 1 = 0 := by
    simp only [sumAt, Finset.smul_sum, htors, Finset.sum_const_zero]
  let a : Place F → QZ := fun v => match v with
    | .inl w => divNat 2 (sumAt (.inl w) 1)
    | .inr _ => 0
  have ha (v : Place F) : (2 * (i.level.order : ℕ)) • a v = 0 := by
    cases v with
    | inl w =>
      change (2 * (i.level.order : ℕ)) • divNat 2 (sumAt (.inl w) 1) = 0
      rw [Nat.mul_comm, mul_smul, nsmul_divNat (by decide), htrace_tors]
    | inr v => exact smul_zero _
  have ha_support (v : Place F) (hv : v ∉ i.places) : a v = 0 := by
    cases v with
    | inr v => rfl
    | inl w =>
      change divNat 2 (sumAt (.inl w) 1) = 0
      simp [sumAt, hsupport _ hv, divNat_zero]
  let A (v : Place F) := if v = .inr v₀ then -∑ w ∈ i.places, a w else a v
  have hA : ∑ v ∈ i.places, A v = 0 := by
    rw [← Finset.add_sum_erase _ _ hv₀]
    have h₁ : A (.inr v₀) = -∑ w ∈ i.places, a w := ite_eq_left rfl
    rw [h₁, Finset.sum_congr rfl (fun w hw => ite_eq_right (Finset.ne_of_mem_erase hw)),
      ← Finset.add_sum_erase _ _ hv₀]
    change -(0 + _) + _ = _
    rw [zero_add, neg_add_cancel]
  let b' (v : Place F) (θ : i.level.Quot) := b v θ - A v
  have hsupport' (v : Place F) (hv : v ∉ i.places) (θ : i.level.Quot) : b' v θ = 0 := by
    have hne : v ≠ .inr v₀ := fun e => hv (e ▸ hv₀)
    simp only [b', A, ite_eq_right hne, ha_support v hv, hsupport v hv, sub_zero]
  have htors' (v : Place F) (θ : i.level.Quot) : (2 * (i.level.order : ℕ)) • b' v θ = 0 := by
    rw [show b' v θ = b v θ - A v from rfl, smul_sub, mul_smul, htors, smul_zero]
    have h : (2 * (i.level.order : ℕ)) • A v = 0 := by
      by_cases hv : v = .inr v₀ <;> simp [A, hv, smul_neg, Finset.smul_sum, ha]
    rw [h, sub_zero]
  have hsum' (θ : i.level.Quot) : ∑ v ∈ i.places, b' v θ = 0 := by
    simp only [b', Finset.sum_sub_distrib, hsum, hA, sub_self]
  have hB (w : InfinitePlace F) (θ : i.level.Quot) :
      if conjQ ι i w = 1 then b' (.inl w) θ = 0
      else b' (.inl w) θ + b' (.inl w) (θ * conjQ ι i w) = 0 := by
    have h₁ : ∀ θ : i.level.Quot, sumAt (.inl w) θ =
        if conjQ ι i w = 1 then b (.inl w) θ else b (.inl w) θ + b (.inl w) (θ * conjQ ι i w) := by
      intro θ
      have e := sum_atPlace_inl ι i w (fun τ => b (.inl w) (θ * i.incl ι (.inl w) τ))
      split_ifs with hw
      · rw [ite_eq_left hw, map_one, mul_one] at e
        exact e
      · rw [ite_eq_right hw, map_one, mul_one] at e
        exact e
    have hdbl : 2 • a (.inl w) = sumAt (.inl w) 1 := nsmul_divNat (by decide) _
    by_cases hw : conjQ ι i w = 1
    · rw [ite_eq_left hw]
      have hz' (g : Γ) (η : i.level.Quot) : (z g).val (.inl w) η = 0 := by
        have e := (z g).property.2.2.1 (.inl w) η
        rwa [sum_atPlace_inl ι i w, ite_eq_left hw, map_one, mul_one] at e
      have hbzero : ∀ θ, b (.inl w) θ = 0 := hzero (.inl w) hz'
      have hh : sumAt (.inl w) 1 = 0 := by simp [sumAt, hbzero]
      simp [b', A, a, hbzero, hh, divNat_zero]
    · rw [ite_eq_right hw]
      have e := htrace (.inl w) θ
      rw [h₁ θ, ite_eq_right hw, ← hdbl] at e
      simp only [b', A, Sum.inl_ne_inr, ite_false]
      rw [sub_add_sub_comm, e, two_nsmul, sub_self]
  let i₂ : Index F := ⟨⟨i.level.subgroup, 2 * i.level.order⟩, i.places⟩
  let h₂ : i ≤ i₂ := ⟨⟨le_rfl, dvd_mul_left _ _⟩, Finset.Subset.refl _⟩
  let V := i.places.toRight
  have hV (v : HeightOneSpectrum (𝓞 F)) (hv : (.inr v : Place F) ∈ i.places) : v ∈ V :=
    Finset.mem_toRight.mpr hv
  obtain ⟨j, hj, hplaces, ho, hdiv⟩ := exists_index_dvd_card_fibre ι i₂ V i₂.level.order.pos
  have hpl : j.places = i.places := hplaces
  let h := Index.trans h₂ hj
  let pfun (v : Place F) (θ : j.level.Quot) : QZ := b' v (quotMap h.1 θ)
  have hp : pfun ∈ characters ι j := by
    refine ⟨fun v hv θ => hsupport' v (hpl ▸ hv) _, ?_, ?_, ?_⟩
    · intro v θ
      change (j.level.order : ℕ) • b' v (quotMap h.1 θ) = 0
      rw [ho]
      exact htors' v _
    · intro v θ
      have he (τ : (j.atPlace ι v).Quot) :
          pfun v (θ * j.incl ι v τ) = b' v (quotMap h.1 θ *
            i.incl ι v (quotMap (Index.atPlace_le ι h v) τ)) := by
        dsimp only [pfun]
        rw [map_mul, Index.quotMap_incl ι h v]
      cases v with
      | inr v =>
        by_cases hv : (.inr v : Place F) ∈ i.places
        · rw [Finset.sum_congr rfl fun τ _ => he τ]
          exact sum_comp_quotMap_eq_zero (Index.atPlace_le ι h (.inr v))
            (fun x => b' (.inr v) (quotMap h.1 θ * i.incl ι (.inr v) x))
            (fun x => htors' _ _) (hdiv v (hV v hv))
        · exact Finset.sum_eq_zero fun τ _ => hsupport' (.inr v) hv _
      | inl w =>
        rw [sum_atPlace_inl ι j w]
        have h₁ : pfun (.inl w) (θ * j.incl ι (.inl w) 1) = b' (.inl w) (quotMap h.1 θ) := by
          rw [map_one, mul_one]
        have h₂' : pfun (.inl w) (θ * j.incl ι (.inl w) (QuotientGroup.mk (localConj w))) =
            b' (.inl w) (quotMap h.1 θ * conjQ ι i w) := by
          change b' (.inl w) (quotMap h.1 (θ * conjQ ι j w)) = _
          rw [map_mul, quotMap_conjQ ι h w]
        rw [h₁, h₂']
        by_cases hw : conjQ ι i w = 1
        · have hrow (η : i.level.Quot) : b' (.inl w) η = 0 := by
            simpa only [ite_eq_left hw] using hB w η
          simp only [hw, mul_one, hrow, zero_add, ite_self]
        · have hjw : conjQ ι j w ≠ 1 := by
            intro e
            exact hw (by rw [← quotMap_conjQ ι h w, e, map_one])
          simpa only [ite_eq_right hjw, ite_eq_right hw] using hB w (quotMap h.1 θ)
    · intro θ
      rw [hpl]
      exact hsum' _
  refine ⟨j, h, ⟨pfun, hp⟩, fun σ => ?_⟩
  ext v θ
  change (z σ).val v (quotMap h.1 θ) = pfun v (σ⁻¹ • θ) - pfun v θ
  simp only [pfun, quotMap_smul, b', hd]
  abel

/-- Enlarging the index kills any continuous crossed homomorphism into the finite
character group. This is vanishing in the direct limit, not levelwise vanishing. -/
theorem exists_character_coboundary (z : Γ → M ι i) (hc : Continuous z)
    (hz : ∀ σ τ, z (σ * τ) = z σ + σ • z τ) :
    ∃ (j : Index F) (h : i ≤ j) (p : M ι j), ∀ σ, inflate ι h (z σ) = σ • p - p := by
  classical
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((isOpen_discrete ({0} : Set (M ι i))).preimage hc) (cocycle_zero_at_one hz)
  obtain ⟨Q, hQ⟩ := Ideal.exists_maximal (𝓞 F)
  let v₀ : HeightOneSpectrum (𝓞 F) :=
    ⟨Q, hQ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField F)⟩
  let k : Index F := ⟨⟨i.level.subgroup ⊓ U, i.level.order⟩, insert (.inr v₀) i.places⟩
  let h : i ≤ k := ⟨⟨inf_le_left, dvd_rfl⟩, Finset.subset_insert _ _⟩
  have hcoc (σ τ : Γ) : inflate ι h (z (σ * τ)) = inflate ι h (z σ) + σ • inflate ι h (z τ) := by
    rw [hz, map_add, inflate_smul]
  have hkill (σ : Γ) (hσ : σ ∈ k.level.subgroup) : inflate ι h (z σ) = 0 := by
    have e : z σ = 0 := hU hσ.2
    rw [e, map_zero]
  obtain ⟨j, h', p, hp⟩ := exists_character_primitive_of_vanishing _ hcoc hkill
    (Finset.mem_insert_self (.inr v₀) i.places)
  refine ⟨j, Index.trans h h', p, fun σ => ?_⟩
  rw [← inflate_trans h h']
  exact hp σ

/-- The character-side vanishing in degree one, expressed by eventual
principality of each continuous crossed homomorphism. -/
def CharacterH1VanishingStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (i : Index F) (z : Gal(AlgebraicClosure F/F) → M ι i),
    Continuous z → (∀ σ τ, z (σ * τ) = z σ + σ • z τ) →
    ∃ (j : Index F) (h : i ≤ j) (p : M ι j), ∀ σ, inflate ι h (z σ) = σ • p - p

theorem characterH1Vanishing : CharacterH1VanishingStatement.{u} := by
  intro F _ _ ι i z hc hz
  exact exists_character_coboundary z hc hz

end Langlands.Endoscopy.Rigid.Global
