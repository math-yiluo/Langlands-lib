import Langlands.Endoscopy.Rigid.Global.GlobalDegreeGrowth
import Langlands.Endoscopy.Rigid.Global.LocalVanishingCharacters
import Langlands.Endoscopy.Rigid.ArchimedeanGalois

/-! # Free character coordinates for global vanishing

For a global index `i` and a finite place `v₀` of `i`, the group `free v₀ i` consists of the
torsion functions on places and the finite Galois quotient supported at the finite places of `i`
other than `v₀` and at the real places of `i`, with no further condition. The map `balance`
replaces the coordinate at a real place `w` by its difference along the local complex
conjugation, and puts at `v₀` minus the sum of the other coordinates. After pulling back to an
index whose local degrees at the finite places of `i` are divisible by the exponent of `i`, the
result is a character of the global rigid band (`toCharacters`).
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField IsDedekindDomain Galois

universe u

section Fibres

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]

/-- A pullback along the finite quotient map vanishes in sum if the fibre sizes kill the values. -/
theorem sum_comp_quotMap_eq_zero {a b : Level K L} (h : a ≤ b) (f : a.Quot → AddCircle (1 : ℚ))
    {n : ℕ} (hf : ∀ x, n • f x = 0) (hdiv : ∀ x, n ∣ (fibre h x).card) :
    ∑ y, f (quotMap h y) = 0 := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (quotMap h)]
  refine Finset.sum_eq_zero fun x _ => ?_
  calc
    _ = (fibre h x).card • f x := by
      rw [← Finset.sum_const]
      exact Finset.sum_congr (by ext y; simp [mem_fibre]) fun y hy => by
        rw [(Finset.mem_filter.mp hy).2]
    _ = 0 := by
      obtain ⟨k, hk⟩ := hdiv x
      rw [hk, mul_comm, mul_smul, hf, smul_zero]

end Fibres

section Involution

variable {Q : Type*} [Group Q]

/-- The partition of a group into the pairs `{θ, θ * c}` for an involution `c`. -/
def pairSetoid (c : Q) (hc : c * c = 1) : Setoid Q where
  r θ θ' := θ' = θ ∨ θ' = θ * c
  iseqv := by
    refine ⟨fun θ => Or.inl rfl, fun {θ θ'} h => ?_, fun {θ θ' θ''} h h' => ?_⟩
    · rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by rw [mul_assoc, hc, mul_one])
    · rcases h with rfl | rfl <;> rcases h' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (by rw [mul_assoc, hc, mul_one])

/-- The chosen representative of the pair of `θ`. -/
def pairRep (c : Q) (hc : c * c = 1) (θ : Q) : Q :=
  (Quotient.mk (pairSetoid c hc) θ).out

theorem pairRep_mul (c : Q) (hc : c * c = 1) (θ : Q) :
    pairRep c hc (θ * c) = pairRep c hc θ := by
  unfold pairRep
  congr 1
  exact Quotient.sound (Or.inl rfl) |>.symm.trans (Quotient.sound (Or.inr rfl)) |>.symm

theorem pairRep_eq_or (c : Q) (hc : c * c = 1) (θ : Q) :
    pairRep c hc θ = θ ∨ pairRep c hc θ = θ * c :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (pairSetoid c hc) θ)) |> fun h =>
    (pairSetoid c hc).iseqv.symm h

end Involution

variable {F : Type u} [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))

section LocalConj

/-- The completion at a real place is `ℝ`. -/
def realEquiv (w : InfinitePlace F) (hw : w.IsReal) : Completion (F := F) (.inl w) ≃+* ℝ :=
  InfinitePlace.Completion.ringEquivRealOfIsReal hw

/-- The completion at a complex place is `ℂ`. -/
def complexEquiv (w : InfinitePlace F) (hw : ¬ w.IsReal) : Completion (F := F) (.inl w) ≃+* ℂ :=
  InfinitePlace.Completion.ringEquivComplexOfIsComplex (InfinitePlace.not_isReal_iff_isComplex.mp hw)

open Classical in
/-- Complex conjugation at a real place; the identity at a complex place. -/
def localConj (w : InfinitePlace F) :
    Gal(AlgebraicClosure (Completion (F := F) (.inl w))/Completion (F := F) (.inl w)) :=
  if hw : w.IsReal then ArchimedeanGalois.conj (realEquiv w hw) else 1

theorem localConj_of_isReal (w : InfinitePlace F) (hw : w.IsReal) :
    localConj w = ArchimedeanGalois.conj (realEquiv w hw) := by
  unfold localConj
  simp [hw]

theorem localConj_of_not_isReal (w : InfinitePlace F) (hw : ¬ w.IsReal) : localConj w = 1 := by
  unfold localConj
  simp [hw]

theorem localConj_mul_self (w : InfinitePlace F) : localConj w * localConj w = 1 := by
  by_cases hw : w.IsReal
  · rw [localConj_of_isReal w hw]
    exact ArchimedeanGalois.conj_mul_self _
  · rw [localConj_of_not_isReal w hw, mul_one]

theorem eq_one_or_eq_localConj (w : InfinitePlace F)
    (σ : Gal(AlgebraicClosure (Completion (F := F) (.inl w))/Completion (F := F) (.inl w))) :
    σ = 1 ∨ σ = localConj w := by
  by_cases hw : w.IsReal
  · rw [localConj_of_isReal w hw]
    exact ArchimedeanGalois.eq_one_or_eq_conj _ σ
  · exact Or.inl (ArchimedeanGalois.eq_one_of_complex (complexEquiv w hw) σ)

/-- At a real place the local conjugation inverts the roots of unity. -/
theorem decomp_localConj_apply (w : InfinitePlace F) (hw : w.IsReal) {ζ : AlgebraicClosure F}
    {k : ℕ} (hk : 0 < k) (hζ : ζ ^ k = 1) : decomp ι (.inl w) (localConj w) ζ = ζ⁻¹ := by
  have h := decompositionHom_apply (embedding ι (.inl w)) (localConj w) ζ
  change embedding ι (.inl w) (decomp ι (.inl w) (localConj w) ζ) = _ at h
  have hζ' : (embedding ι (.inl w) ζ) ^ k = 1 := by rw [← map_pow, hζ, map_one]
  have hc : localConj w (embedding ι (.inl w) ζ) = (embedding ι (.inl w) ζ)⁻¹ := by
    rw [localConj_of_isReal w hw]
    exact ArchimedeanGalois.conj_apply_of_pow_eq_one _ hk hζ'
  apply (embedding ι (.inl w)).toRingHom.injective
  change embedding ι (.inl w) _ = embedding ι (.inl w) _
  rw [h, map_inv₀, hc]

/-- The image of the local conjugation in a global finite quotient. -/
def conjQ (i : Index F) (w : InfinitePlace F) : i.level.Quot :=
  i.incl ι (.inl w) (QuotientGroup.mk (localConj w))

theorem conjQ_mul_self (i : Index F) (w : InfinitePlace F) : conjQ ι i w * conjQ ι i w = 1 := by
  rw [conjQ, ← map_mul, ← QuotientGroup.mk_mul, localConj_mul_self, QuotientGroup.mk_one,
    map_one]

theorem quotMap_conjQ {i j : Index F} (h : i ≤ j) (w : InfinitePlace F) :
    quotMap h.1 (conjQ ι j w) = conjQ ι i w :=
  Index.quotMap_incl ι h _ _

end LocalConj


section Quotients

variable {G : Type*} [Group G] {U : Subgroup G} [U.Normal]

theorem smul_quot_eq_mul (σ : G) (θ : G ⧸ U) : σ • θ = (σ : G ⧸ U) * θ := by
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective θ
  rfl

end Quotients

open Classical in
/-- At an infinite place, a sum over the local finite quotient has at most two terms. -/
theorem sum_atPlace_inl {A : Type*} [AddCommMonoid A] (i : Index F) (w : InfinitePlace F)
    (f : (i.atPlace ι (.inl w)).Quot → A) :
    ∑ τ, f τ = if conjQ ι i w = 1 then f 1 else f 1 + f (QuotientGroup.mk (localConj w)) := by
  let a : (i.atPlace ι (.inl w)).Quot := QuotientGroup.mk (localConj w)
  have huniv : (Finset.univ : Finset (i.atPlace ι (.inl w)).Quot) = {1, a} := by
    ext τ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective τ
    rcases eq_one_or_eq_localConj w σ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have ha : conjQ ι i w = 1 ↔ a = 1 :=
    ⟨fun h => Index.incl_injective ι i (.inl w) (h.trans (map_one _).symm),
      fun h => (congrArg (i.incl ι (.inl w)) h).trans (map_one _)⟩
  rw [huniv]
  split_ifs with h
  · rw [ha.mp h, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton]
  · exact Finset.sum_pair (Ne.symm (mt ha.mpr h))

variable (v₀ : HeightOneSpectrum (𝓞 F))

section Free

open Classical in
/-- The places carrying free coordinates: those of `i` other than `v₀` and other than the
complex places. -/
def freePlaces (i : Index F) : Finset (Place F) :=
  i.places.filter fun v => v ≠ .inr v₀ ∧ ∀ w : InfinitePlace F, v = .inl w → w.IsReal

open Classical in
theorem mem_freePlaces {i : Index F} {v : Place F} : v ∈ freePlaces v₀ i ↔
    v ∈ i.places ∧ v ≠ .inr v₀ ∧ ∀ w : InfinitePlace F, v = .inl w → w.IsReal :=
  Finset.mem_filter

/-- Torsion functions supported on `freePlaces`, with no further condition. -/
def free (i : Index F) : AddSubgroup (Place F → i.level.Quot → AddCircle (1 : ℚ)) where
  carrier := {ψ | (∀ v, v ∉ freePlaces v₀ i → ∀ θ, ψ v θ = 0) ∧
    ∀ v θ, (i.level.order : ℕ) • ψ v θ = 0}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ => smul_zero _⟩
  add_mem' := by
    rintro ψ φ ⟨a, b⟩ ⟨c, d⟩
    refine ⟨fun v hv θ => ?_, fun v θ => ?_⟩
    · simp only [Pi.add_apply, a v hv, c v hv, add_zero]
    · simp only [Pi.add_apply, smul_add, b, d, add_zero]
  neg_mem' := by
    rintro ψ ⟨a, b⟩
    refine ⟨fun v hv θ => ?_, fun v θ => ?_⟩
    · simp only [Pi.neg_apply, a v hv, neg_zero]
    · simp only [Pi.neg_apply, smul_neg, b, neg_zero]

instance (i : Index F) : DistribMulAction Gal(AlgebraicClosure F/F) (free v₀ i) where
  smul σ ψ := ⟨fun v θ => ψ.val v (σ⁻¹ • θ),
    fun v hv θ => ψ.property.1 v hv _, fun v θ => ψ.property.2 v _⟩
  one_smul ψ := by
    ext v θ
    change ψ.val v ((1 : Gal(AlgebraicClosure F/F))⁻¹ • θ) = _
    rw [inv_one, one_smul]
  mul_smul σ τ ψ := by
    ext v θ
    change ψ.val v ((σ * τ)⁻¹ • θ) = ψ.val v (τ⁻¹ • σ⁻¹ • θ)
    rw [mul_inv_rev, mul_smul]
  smul_add _ _ _ := rfl
  smul_zero _ := rfl

variable {v₀} in
theorem free.smul_val {i : Index F} (σ : Gal(AlgebraicClosure F/F)) (ψ : free v₀ i)
    (v : Place F) (θ : i.level.Quot) : (σ • ψ).val v θ = ψ.val v (σ⁻¹ • θ) := rfl

theorem free_apply_inr_self {i : Index F} (ψ : free v₀ i) (θ : i.level.Quot) :
    ψ.val (.inr v₀) θ = 0 :=
  ψ.property.1 _ (fun h => ((mem_freePlaces v₀).mp h).2.1 rfl) θ

theorem free_apply_of_not_mem {i : Index F} (ψ : free v₀ i) {v : Place F} (hv : v ∉ i.places)
    (θ : i.level.Quot) : ψ.val v θ = 0 :=
  ψ.property.1 _ (fun h => hv ((mem_freePlaces v₀).mp h).1) θ

end Free

section Balance

/-- Differences along the local conjugation at infinite places; the identity at finite places. -/
def diff (i : Index F) (ψ : Place F → i.level.Quot → AddCircle (1 : ℚ)) :
    Place F → i.level.Quot → AddCircle (1 : ℚ)
  | .inl w, θ => ψ (.inl w) θ - ψ (.inl w) (θ * conjQ ι i w)
  | .inr u, θ => ψ (.inr u) θ

open Classical in
/-- `diff`, with minus the sum of all other coordinates placed at `v₀`. -/
def balance (i : Index F) (ψ : Place F → i.level.Quot → AddCircle (1 : ℚ)) :
    Place F → i.level.Quot → AddCircle (1 : ℚ) := fun v θ =>
  if v = .inr v₀ then -∑ u ∈ i.places, diff ι i ψ u θ else diff ι i ψ v θ

variable {ι v₀} {i : Index F}

theorem balance_of_ne {ψ : Place F → i.level.Quot → AddCircle (1 : ℚ)} {v : Place F}
    (hv : v ≠ .inr v₀) (θ : i.level.Quot) : balance ι v₀ i ψ v θ = diff ι i ψ v θ := by
  simp [balance, hv]

theorem balance_self (ψ : Place F → i.level.Quot → AddCircle (1 : ℚ)) (θ : i.level.Quot) :
    balance ι v₀ i ψ (.inr v₀) θ = -∑ u ∈ i.places, diff ι i ψ u θ := by
  simp [balance]

theorem diff_add (ψ φ : Place F → i.level.Quot → AddCircle (1 : ℚ)) (v : Place F)
    (θ : i.level.Quot) : diff ι i (ψ + φ) v θ = diff ι i ψ v θ + diff ι i φ v θ := by
  cases v with
  | inl w => simp only [diff, Pi.add_apply]; abel
  | inr u => rfl

theorem balance_add (ψ φ : Place F → i.level.Quot → AddCircle (1 : ℚ)) (v : Place F)
    (θ : i.level.Quot) :
    balance ι v₀ i (ψ + φ) v θ = balance ι v₀ i ψ v θ + balance ι v₀ i φ v θ := by
  by_cases hv : v = .inr v₀
  · subst hv
    simp only [balance_self, diff_add, Finset.sum_add_distrib, neg_add]
  · simp only [balance_of_ne hv, diff_add]

theorem diff_zero (v : Place F) (θ : i.level.Quot) : diff ι i 0 v θ = 0 := by
  cases v with
  | inl w => exact sub_self _
  | inr u => rfl

theorem balance_zero (v : Place F) (θ : i.level.Quot) : balance ι v₀ i 0 v θ = 0 := by
  by_cases hv : v = .inr v₀
  · subst hv
    rw [balance_self, Finset.sum_eq_zero fun u _ => diff_zero u θ, neg_zero]
  · rw [balance_of_ne hv, diff_zero]

theorem diff_smul (σ : Gal(AlgebraicClosure F/F)) (ψ : Place F → i.level.Quot → AddCircle (1 : ℚ))
    (v : Place F) (θ : i.level.Quot) :
    diff ι i (fun v θ => ψ v (σ⁻¹ • θ)) v θ = diff ι i ψ v (σ⁻¹ • θ) := by
  cases v with
  | inl w => simp only [diff, smul_mul_quot]
  | inr u => rfl

theorem balance_smul (σ : Gal(AlgebraicClosure F/F))
    (ψ : Place F → i.level.Quot → AddCircle (1 : ℚ)) (v : Place F) (θ : i.level.Quot) :
    balance ι v₀ i (fun v θ => ψ v (σ⁻¹ • θ)) v θ = balance ι v₀ i ψ v (σ⁻¹ • θ) := by
  by_cases hv : v = .inr v₀
  · subst hv
    simp only [balance_self, diff_smul]
  · simp only [balance_of_ne hv, diff_smul]

theorem order_smul_diff {ψ : Place F → i.level.Quot → AddCircle (1 : ℚ)}
    (hψ : ∀ v θ, (i.level.order : ℕ) • ψ v θ = 0) (v : Place F) (θ : i.level.Quot) :
    (i.level.order : ℕ) • diff ι i ψ v θ = 0 := by
  cases v with
  | inl w => simp only [diff, smul_sub, hψ, sub_zero]
  | inr u => exact hψ _ _

theorem order_smul_balance {ψ : Place F → i.level.Quot → AddCircle (1 : ℚ)}
    (hψ : ∀ v θ, (i.level.order : ℕ) • ψ v θ = 0) (v : Place F) (θ : i.level.Quot) :
    (i.level.order : ℕ) • balance ι v₀ i ψ v θ = 0 := by
  by_cases hv : v = .inr v₀
  · subst hv
    rw [balance_self, smul_neg, Finset.smul_sum,
      Finset.sum_eq_zero fun u _ => order_smul_diff hψ u θ, neg_zero]
  · rw [balance_of_ne hv]
    exact order_smul_diff hψ v θ

theorem balance_free_of_not_mem (hv₀ : .inr v₀ ∈ i.places) (ψ : free v₀ i) {v : Place F}
    (hv : v ∉ i.places) (θ : i.level.Quot) : balance ι v₀ i ψ.val v θ = 0 := by
  have hne : v ≠ .inr v₀ := fun h => hv (h ▸ hv₀)
  rw [balance_of_ne hne]
  cases v with
  | inl w =>
    simp only [diff, free_apply_of_not_mem v₀ ψ hv, sub_zero]
  | inr u => exact free_apply_of_not_mem v₀ ψ hv θ

theorem sum_balance_free (hv₀ : .inr v₀ ∈ i.places) (ψ : free v₀ i) (θ : i.level.Quot) :
    ∑ v ∈ i.places, balance ι v₀ i ψ.val v θ = 0 := by
  classical
  rw [← Finset.add_sum_erase _ _ hv₀, balance_self,
    Finset.sum_congr rfl fun v hv => balance_of_ne (Finset.ne_of_mem_erase hv) θ,
    ← Finset.add_sum_erase _ _ hv₀]
  change -(ψ.val (.inr v₀) θ + _) + _ = _
  rw [free_apply_inr_self v₀ ψ θ, zero_add, neg_add_cancel]

end Balance

section ToCharacters

variable {ι v₀} {i j : Index F}

theorem sum_balance_inr (h : i ≤ j) (hv₀ : .inr v₀ ∈ i.places)
    (hdiv : ∀ u : HeightOneSpectrum (𝓞 F), .inr u ∈ i.places →
      ∀ τ, (i.level.order : ℕ) ∣ (fibre (Index.atPlace_le ι h (.inr u)) τ).card)
    (ψ : free v₀ i) (u : HeightOneSpectrum (𝓞 F)) (θ : j.level.Quot) :
    ∑ τ : (j.atPlace ι (.inr u)).Quot,
      balance ι v₀ i ψ.val (.inr u) (quotMap h.1 (θ * j.incl ι (.inr u) τ)) = 0 := by
  have e (τ : (j.atPlace ι (.inr u)).Quot) : quotMap h.1 (θ * j.incl ι (.inr u) τ) =
      quotMap h.1 θ * i.incl ι (.inr u) (quotMap (Index.atPlace_le ι h (.inr u)) τ) := by
    rw [map_mul, Index.quotMap_incl ι h]
  rw [Finset.sum_congr rfl fun τ _ => congrArg (balance ι v₀ i ψ.val (.inr u)) (e τ)]
  by_cases hu : (.inr u : Place F) ∈ i.places
  · exact sum_comp_quotMap_eq_zero (Index.atPlace_le ι h (.inr u))
      (fun x => balance ι v₀ i ψ.val (.inr u) (quotMap h.1 θ * i.incl ι (.inr u) x))
      (fun x => order_smul_balance ψ.property.2 _ _) (hdiv u hu)
  · exact Finset.sum_eq_zero fun τ _ => balance_free_of_not_mem hv₀ ψ hu _

theorem sum_balance_inl (h : i ≤ j) (ψ : free v₀ i) (w : InfinitePlace F) (θ : j.level.Quot) :
    ∑ τ : (j.atPlace ι (.inl w)).Quot,
      balance ι v₀ i ψ.val (.inl w) (quotMap h.1 (θ * j.incl ι (.inl w) τ)) = 0 := by
  let c : (j.atPlace ι (.inl w)).Quot := QuotientGroup.mk (localConj w)
  let f : (j.atPlace ι (.inl w)).Quot → AddCircle (1 : ℚ) := fun τ =>
    ψ.val (.inl w) (quotMap h.1 θ * i.incl ι (.inl w) (quotMap (Index.atPlace_le ι h (.inl w)) τ))
  have hcq : conjQ ι i w = i.incl ι (.inl w) (quotMap (Index.atPlace_le ι h (.inl w)) c) := rfl
  have key (τ : (j.atPlace ι (.inl w)).Quot) :
      balance ι v₀ i ψ.val (.inl w) (quotMap h.1 (θ * j.incl ι (.inl w) τ)) =
        f τ - f (τ * c) := by
    rw [balance_of_ne Sum.inl_ne_inr]
    change ψ.val (.inl w) _ - ψ.val (.inl w) (_ * conjQ ι i w) = _
    rw [hcq, map_mul, Index.quotMap_incl ι h]
    simp only [f, map_mul, mul_assoc]
  have hc : ∑ τ, f (τ * c) = ∑ τ, f τ := Equiv.sum_comp (Equiv.mulRight c) f
  rw [Finset.sum_congr rfl fun τ _ => key τ, Finset.sum_sub_distrib, hc, sub_self]

theorem balance_comp_mem_characters (h : i ≤ j) (hpl : j.places = i.places)
    (hv₀ : .inr v₀ ∈ i.places)
    (hdiv : ∀ u : HeightOneSpectrum (𝓞 F), .inr u ∈ i.places →
      ∀ τ, (i.level.order : ℕ) ∣ (fibre (Index.atPlace_le ι h (.inr u)) τ).card)
    (ψ : free v₀ i) :
    (fun v θ => balance ι v₀ i ψ.val v (quotMap h.1 θ)) ∈ characters ι j := by
  refine ⟨fun v hv θ => ?_, fun v θ => ?_, fun v θ => ?_, fun θ => ?_⟩
  · rw [hpl] at hv
    exact balance_free_of_not_mem hv₀ ψ hv _
  · obtain ⟨m, hm⟩ := h.1.2
    change (j.level.order : ℕ) • balance ι v₀ i ψ.val v (quotMap h.1 θ) = 0
    rw [hm, mul_comm, mul_smul, order_smul_balance ψ.property.2, smul_zero]
  · cases v with
    | inr u => exact sum_balance_inr h hv₀ hdiv ψ u θ
    | inl w => exact sum_balance_inl h ψ w θ
  · exact (congrArg (fun s : Finset (Place F) =>
      ∑ v ∈ s, balance ι v₀ i ψ.val v (quotMap h.1 θ)) hpl).trans (sum_balance_free hv₀ ψ _)

/-- Pulling back `balance` to an index with divisible local degrees gives characters. -/
def toCharacters (h : i ≤ j) (hpl : j.places = i.places) (hv₀ : .inr v₀ ∈ i.places)
    (hdiv : ∀ u : HeightOneSpectrum (𝓞 F), .inr u ∈ i.places →
      ∀ τ, (i.level.order : ℕ) ∣ (fibre (Index.atPlace_le ι h (.inr u)) τ).card) :
    free v₀ i →+ M ι j where
  toFun ψ := ⟨_, balance_comp_mem_characters h hpl hv₀ hdiv ψ⟩
  map_zero' := by
    ext v θ
    exact balance_zero v _
  map_add' ψ φ := by
    ext v θ
    exact balance_add ψ.val φ.val v _

theorem toCharacters_apply (h : i ≤ j) (hpl : j.places = i.places) (hv₀ : .inr v₀ ∈ i.places)
    (hdiv : ∀ u : HeightOneSpectrum (𝓞 F), .inr u ∈ i.places →
      ∀ τ, (i.level.order : ℕ) ∣ (fibre (Index.atPlace_le ι h (.inr u)) τ).card) (ψ : free v₀ i) (v : Place F) (θ : j.level.Quot) :
    (toCharacters h hpl hv₀ hdiv ψ).val v θ = balance ι v₀ i ψ.val v (quotMap h.1 θ) := rfl

theorem toCharacters_smul (h : i ≤ j) (hpl : j.places = i.places) (hv₀ : .inr v₀ ∈ i.places)
    (hdiv : ∀ u : HeightOneSpectrum (𝓞 F), .inr u ∈ i.places →
      ∀ τ, (i.level.order : ℕ) ∣ (fibre (Index.atPlace_le ι h (.inr u)) τ).card) (σ : Gal(AlgebraicClosure F/F)) (ψ : free v₀ i) :
    toCharacters h hpl hv₀ hdiv (σ • ψ) = σ • toCharacters h hpl hv₀ hdiv ψ := by
  ext v θ
  rw [M.smul_val, toCharacters_apply, toCharacters_apply, quotMap_smul]
  exact balance_smul σ ψ.val v _

end ToCharacters

section Lift

variable {ι} {i : Index F}

theorem conjQ_of_not_isReal (w : InfinitePlace F) (hw : ¬ w.IsReal) : conjQ ι i w = 1 := by
  rw [conjQ, localConj_of_not_isReal w hw, QuotientGroup.mk_one, map_one]

theorem char_inl_of_conjQ_eq_one (κ : M ι i) {w : InfinitePlace F} (hc : conjQ ι i w = 1)
    (θ : i.level.Quot) : κ.val (.inl w) θ = 0 := by
  have h := κ.property.2.2.1 (.inl w) θ
  rw [sum_atPlace_inl] at h
  simpa only [hc, ↓reduceIte, map_one, mul_one] using h

theorem char_inl_add (κ : M ι i) {w : InfinitePlace F} (hc : conjQ ι i w ≠ 1)
    (θ : i.level.Quot) : κ.val (.inl w) θ + κ.val (.inl w) (θ * conjQ ι i w) = 0 := by
  have h := κ.property.2.2.1 (.inl w) θ
  rw [sum_atPlace_inl] at h
  simp only [hc, ↓reduceIte, map_one, mul_one] at h
  exact h

open Classical in
/-- A preimage of a character under `balance`: at an infinite place keep the value at the chosen
representative of each pair `{θ, θ c}`; at finite places other than `v₀` keep the value. -/
def liftFun (κ : M ι i) : Place F → i.level.Quot → AddCircle (1 : ℚ)
  | .inl w, θ => if pairRep (conjQ ι i w) (conjQ_mul_self ι i w) θ = θ then κ.val (.inl w) θ else 0
  | .inr u, θ => if u = v₀ then 0 else κ.val (.inr u) θ

theorem liftFun_mem_free (κ : M ι i) : liftFun v₀ κ ∈ free v₀ i := by
  refine ⟨fun v hv θ => ?_, fun v θ => ?_⟩
  · rw [mem_freePlaces] at hv
    by_cases hpl : v ∈ i.places
    · cases v with
      | inl w =>
        have hw : ¬ w.IsReal := fun hw =>
          hv ⟨hpl, Sum.inl_ne_inr, fun w' hw' => (Sum.inl_injective hw') ▸ hw⟩
        simp only [liftFun, char_inl_of_conjQ_eq_one κ (conjQ_of_not_isReal w hw), ite_self]
      | inr u =>
        have hu : u = v₀ := by
          by_contra hu
          exact hv ⟨hpl, fun h => hu (Sum.inr_injective h), fun w h => absurd h Sum.inr_ne_inl⟩
        simp [liftFun, hu]
    · cases v with
      | inl w => simp [liftFun, κ.property.1 _ hpl]
      | inr u => simp [liftFun, κ.property.1 _ hpl]
  · cases v with
    | inl w =>
      simp only [liftFun]
      split_ifs
      · exact κ.property.2.1 _ _
      · exact smul_zero _
    | inr u =>
      simp only [liftFun]
      split_ifs
      · exact smul_zero _
      · exact κ.property.2.1 _ _

/-- The lift of a character to the free coordinates. -/
def lift : M ι i →+ free v₀ i where
  toFun κ := ⟨liftFun v₀ κ, liftFun_mem_free v₀ κ⟩
  map_zero' := by
    ext v θ
    cases v with
    | inl w => simp [liftFun]
    | inr u => simp [liftFun]
  map_add' κ κ' := by
    ext v θ
    cases v with
    | inl w =>
      change liftFun v₀ (κ + κ') (.inl w) θ = liftFun v₀ κ (.inl w) θ + liftFun v₀ κ' (.inl w) θ
      simp only [liftFun]
      split_ifs
      · rfl
      · rw [add_zero]
    | inr u =>
      change liftFun v₀ (κ + κ') (.inr u) θ = liftFun v₀ κ (.inr u) θ + liftFun v₀ κ' (.inr u) θ
      simp only [liftFun]
      split_ifs
      · rw [add_zero]
      · rfl

theorem lift_val (κ : M ι i) : (lift v₀ κ).val = liftFun v₀ κ := rfl

open Classical in
theorem diff_lift (κ : M ι i) (v : Place F) (θ : i.level.Quot) :
    diff ι i (lift v₀ κ).val v θ = if v = .inr v₀ then 0 else κ.val v θ := by
  rw [lift_val]
  cases v with
  | inr u =>
    by_cases hu : u = v₀ <;> simp [diff, liftFun, hu]
  | inl w =>
    rw [ite_eq_right_of_eq_false _ _ (eq_false Sum.inl_ne_inr)]
    change liftFun v₀ κ (.inl w) θ - liftFun v₀ κ (.inl w) (θ * conjQ ι i w) = _
    simp only [liftFun]
    rw [pairRep_mul]
    by_cases hc : conjQ ι i w = 1
    · simp only [char_inl_of_conjQ_eq_one κ hc, ite_self, sub_self]
    · have hne : θ * conjQ ι i w ≠ θ := fun h => hc (mul_eq_left.mp h)
      rcases pairRep_eq_or (conjQ ι i w) (conjQ_mul_self ι i w) θ with h | h
      · simp only [h, Ne.symm hne, ↓reduceIte, sub_zero]
      · simp only [h, hne, ↓reduceIte, zero_sub]
        exact neg_eq_of_add_eq_zero_right ((add_comm _ _).trans (char_inl_add κ hc θ))

theorem balance_lift (κ : M ι i) (hv₀ : .inr v₀ ∈ i.places) (v : Place F) (θ : i.level.Quot) :
    balance ι v₀ i (lift v₀ κ).val v θ = κ.val v θ := by
  classical
  by_cases hv : v = .inr v₀
  · subst hv
    rw [balance_self, Finset.sum_congr rfl fun u _ => diff_lift v₀ κ u θ,
      ← Finset.add_sum_erase _ _ hv₀, ite_eq_left_of_eq_true _ _ (eq_true rfl), zero_add,
      Finset.sum_congr rfl fun u hu => ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hu))]
    have h := κ.property.2.2.2 θ
    rw [← Finset.add_sum_erase _ _ hv₀] at h
    exact (eq_neg_of_add_eq_zero_left h).symm
  · rw [balance_of_ne hv, diff_lift, ite_eq_right_of_eq_false _ _ (eq_false hv)]

end Lift

section Kernel

variable {ι v₀} {i : Index F}

theorem free_inr_of_balance_eq_zero {ψ : free v₀ i} (hψ : ∀ v θ, balance ι v₀ i ψ.val v θ = 0)
    (u : HeightOneSpectrum (𝓞 F)) (θ : i.level.Quot) : ψ.val (.inr u) θ = 0 := by
  by_cases hu : u = v₀
  · subst hu
    exact free_apply_inr_self _ ψ θ
  · have h := hψ (.inr u) θ
    rwa [balance_of_ne (fun h => hu (Sum.inr_injective h))] at h

theorem free_inl_mul_conjQ_of_balance_eq_zero {ψ : free v₀ i}
    (hψ : ∀ v θ, balance ι v₀ i ψ.val v θ = 0) (w : InfinitePlace F) (θ : i.level.Quot) :
    ψ.val (.inl w) (θ * conjQ ι i w) = ψ.val (.inl w) θ := by
  have h := hψ (.inl w) θ
  rw [balance_of_ne Sum.inl_ne_inr] at h
  exact (sub_eq_zero.mp h).symm

end Kernel

section Inflation

variable {ι v₀} {i i' : Index F}

theorem freePlaces_mono (h : i ≤ i') : freePlaces v₀ i ⊆ freePlaces v₀ i' := fun v hv => by
  rw [mem_freePlaces] at hv ⊢
  exact ⟨h.2 hv.1, hv.2⟩

theorem comp_quotMap_mem_free (h : i ≤ i') (ψ : free v₀ i) :
    (fun v θ => ψ.val v (quotMap h.1 θ)) ∈ free v₀ i' := by
  refine ⟨fun v hv θ => ψ.property.1 v (fun h' => hv (freePlaces_mono h h')) _, fun v θ => ?_⟩
  obtain ⟨m, hm⟩ := h.1.2
  change (i'.level.order : ℕ) • ψ.val v (quotMap h.1 θ) = 0
  rw [hm, mul_comm, mul_smul, ψ.property.2, smul_zero]

variable (v₀) in
/-- Inflation of free coordinates along the finite quotient map. -/
def inflFree (h : i ≤ i') : free v₀ i →+ free v₀ i' where
  toFun ψ := ⟨_, comp_quotMap_mem_free h ψ⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem inflFree_apply (h : i ≤ i') (ψ : free v₀ i) (v : Place F) (θ : i'.level.Quot) :
    (inflFree v₀ h ψ).val v θ = ψ.val v (quotMap h.1 θ) := rfl

theorem inflFree_smul (h : i ≤ i') (σ : Gal(AlgebraicClosure F/F)) (ψ : free v₀ i) :
    inflFree v₀ h (σ • ψ) = σ • inflFree v₀ h ψ := by
  ext v θ
  change ψ.val v (σ⁻¹ • quotMap h.1 θ) = ψ.val v (quotMap h.1 (σ⁻¹ • θ))
  rw [quotMap_smul]

theorem diff_inflFree (h : i ≤ i') (ψ : free v₀ i) (v : Place F) (θ : i'.level.Quot) :
    diff ι i' (inflFree v₀ h ψ).val v θ = diff ι i ψ.val v (quotMap h.1 θ) := by
  cases v with
  | inl w =>
    change ψ.val _ _ - ψ.val _ (quotMap h.1 (θ * conjQ ι i' w)) = _
    rw [map_mul, quotMap_conjQ ι h]
    rfl
  | inr u => rfl

theorem balance_inflFree (h : i ≤ i') (hpl : i'.places = i.places) (ψ : free v₀ i)
    (v : Place F) (θ : i'.level.Quot) :
    balance ι v₀ i' (inflFree v₀ h ψ).val v θ = balance ι v₀ i ψ.val v (quotMap h.1 θ) := by
  by_cases hv : v = .inr v₀
  · subst hv
    rw [balance_self, balance_self, Finset.sum_congr hpl fun u _ => diff_inflFree h ψ u θ]
  · rw [balance_of_ne hv, balance_of_ne hv, diff_inflFree]

end Inflation

end Langlands.Endoscopy.Rigid.Global
