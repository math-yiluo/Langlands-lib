import Langlands.Endoscopy.Generic.SkewDrop
import Langlands.Endoscopy.Generic.SkewRankProof

/-! # Equality in the count of skew weight pairs -/

noncomputable section
namespace Langlands.Endoscopy.Generic
namespace SkewDrop
open Matrix Module
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

private theorem obstruction (E : Module.End F V) (k : ℕ) (hk : k + 1 < finrank F V)
    (h : E ^ k = 0) (hd : finrank F (LinearMap.ker E) ≤ 2)
    (hd' : finrank F (LinearMap.ker E ⊓ LinearMap.range E : Submodule F V) ≤ 1) : False := by
  have bound (r : ℕ) : finrank F V ≤ finrank F (LinearMap.range (E ^ r)) + r + 1 := by
    induction r with
    | zero =>
      rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top]
      omega
    | succ r ih =>
      by_cases hr : r = 0
      · subst r
        rw [pow_one]
        have := E.finrank_range_add_finrank_ker
        omega
      let R := LinearMap.range (E ^ r)
      have hR : R ≤ LinearMap.range E := by
        obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
        unfold R
        rw [pow_succ', Module.End.mul_eq_comp]
        exact LinearMap.range_comp_le_range _ _
      have hker : finrank F (LinearMap.ker (E.domRestrict R)) ≤ 1 := by
        rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq R,
          Submodule.map_comap_subtype, inf_comm]
        exact (Submodule.finrank_mono (inf_le_inf_left _ hR)).trans hd'
      have hdim := (E.domRestrict R).finrank_range_add_finrank_ker
      rw [LinearMap.range_domRestrict] at hdim
      have hr' : LinearMap.range (E ^ (r + 1)) = R.map E := by
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.range_comp]
      rw [hr']
      change finrank F V ≤ finrank F R + r + 1 at ih
      omega
  have he := bound k
  rw [h, LinearMap.range_zero, finrank_bot] at he
  omega

variable [CharZero F]

private theorem positive (E H L : Module.End F V) (he : IsNilpotent E)
    (hel : E * L - L * E = H) (hhe : H * E - E * H = (2 : F) • E)
    (hhl : H * L - L * H = -((2 : F) • L)) :
    let W := fun i : ℤ => H.eigenspace (i : F)
    finrank F (LinearMap.ker E ⊓ LinearMap.range E : Submodule F V) ≤
      finrank F (W 1) + finrank F (W 2) := by
  intro W
  obtain ⟨_, hi, _, hm⟩ := sl2Weights E H L he hel hhe hhl
  let B := fun j : ℤ => ⨆ i : ℕ, W (j + i)
  have step (j : ℤ) : finrank F (B j) = finrank F (W j) + finrank F (B (j + 1)) := by
    have hsum : W j ⊔ B (j + 1) = B j := by
      simpa only [B, Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_zero, add_assoc,
        add_comm (1 : ℤ)] using (sup_iSup_nat_succ fun i : ℕ => W (j + i))
    have hd : Disjoint (W j) (B (j + 1)) := by
      refine (hi j).mono_right (iSup_le fun i => ?_)
      exact le_iSup_of_le (j + 1 + i) (le_iSup_of_le (show j + 1 + i ≠ j by omega) le_rfl)
    have hadd := (W j).finrank_sup_add_finrank_inf_eq (B (j + 1))
    rwa [hsum, hd.eq_bot, finrank_bot, add_zero] at hadd
  have hker : LinearMap.ker E ⊓ LinearMap.range E ≤ B 1 :=
    Sl2Weights.ker_inf_range_le hel hhe he
  have hmap : (B 1).map E = B 3 := by
    unfold B
    rw [Submodule.map_iSup]
    refine iSup_congr fun i => ?_
    rw [show (3 : ℤ) + i = (1 + i) + 2 by omega]
    exact hm (1 + i) (by omega)
  have hdim := (E.domRestrict (B 1)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, hmap, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq (B 1), Submodule.map_comap_subtype,
    step 1, show (1 : ℤ) + 1 = 2 by decide, step 2,
    show (2 : ℤ) + 1 = 3 by decide] at hdim
  have hle := Submodule.finrank_mono (le_inf hker inf_le_left)
  omega

omit [CharZero F] in
private theorem strict {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℤ) (d : ℤ → ℕ)
    (opp : ∀ i, ∃ j, w i + w j = 0)
    (small : ∃ a b, a ≠ b ∧ (w a = 0 ∨ w a = 1) ∧ (w b = 0 ∨ w b = 1))
    (idx : ∀ j : ℤ, ∃ t : Fin (d j) ↪ ι, ∀ i, w (t i) = j)
    (hker : 1 < d 0 + d 1) (hd : d 0 + d 1 ≤ 2 → d 1 + d 2 ≤ 1 → False)
    [Fintype {p : ι × ι // WeightPairs.Good (1 : F) w p.1 p.2}] :
    Fintype.card ι < Fintype.card {p : ι × ι // WeightPairs.Good (1 : F) w p.1 p.2} := by
  let P := {p : ι × ι // WeightPairs.Good (1 : F) w p.1 p.2}
  let f : P → ι := fun p => p.val.1
  apply Fintype.card_lt_of_surjective_not_injective f (WeightPairs.surj 1 w opp small)
  intro hinj
  have unique (i j k : ι) (hij : i ≠ j) (hik : i ≠ k)
      (hj : w i + w j = 0 ∨ w i + w j = 1)
      (hk : w i + w k = 0 ∨ w i + w k = 1) : j = k := by
    let p : P := ⟨(i,j), hj, Or.inl hij⟩
    let q : P := ⟨(i,k), hk, Or.inl hik⟩
    exact congrArg (fun u : P => u.val.2) (hinj (show f p = f q from rfl))
  have pos (j : ℤ) (hj : 0 < j) : d j ≤ 1 := by
    by_contra! hj'
    obtain ⟨t,ht⟩ := idx j
    let a : Fin (d j) := ⟨0,by omega⟩
    let b : Fin (d j) := ⟨1,hj'⟩
    have ha := ht a
    have hb := ht b
    obtain ⟨i,hi⟩ := opp (t a)
    have e := unique i (t a) (t b) (by rintro rfl; omega) (by rintro rfl; omega)
      (by omega) (by omega)
    exact zero_ne_one (α := ℕ) (congrArg Fin.val (t.injective e))
  have z : d 0 ≤ 2 := by
    by_contra! hz
    obtain ⟨t,ht⟩ := idx 0
    let a : Fin (d 0) := ⟨0,by omega⟩
    let b : Fin (d 0) := ⟨1,by omega⟩
    let c : Fin (d 0) := ⟨2,hz⟩
    have e := unique (t c) (t a) (t b)
      (t.injective.ne (by simp [a,c,Fin.ext_iff])) (t.injective.ne (by simp [b,c,Fin.ext_iff]))
      (by simp [ht]) (by simp [ht])
    exact zero_ne_one (α := ℕ) (congrArg Fin.val (t.injective e))
  have h₁ := pos 1 (by decide)
  have h₂ := pos 2 (by decide)
  by_cases e : d 1 = 0
  · exact hd (by omega) (by omega)
  obtain ⟨u,hu⟩ := idx 0
  obtain ⟨v,hv⟩ := idx 1
  let i := v ⟨0,by omega⟩
  let j := u ⟨0,by omega⟩
  have hi : w i = 1 := hv _
  have hj : w j = 0 := hu _
  obtain ⟨k,hk⟩ := opp i
  have eq := unique i j k (by intro he; rw [he] at hi; omega)
    (by rintro rfl; omega) (by omega) (by omega)
  rw [eq] at hj
  omega

end SkewDrop
open Matrix Module SkewDrop

/-- A short nilpotent string bound forces extra ordered weight pairs. -/
theorem skewDrop : SkewDropStatement := by
  classical
  intro F _ _ ι _ _ b V hb hs hv x k hk hpow
  have hx : IsNilpotent x.val := ⟨k,hpow⟩
  let L : Matrix ι ι F ≃ₐ[F] Module.End F (ι → F) := Matrix.toLinAlgEquiv'
  have hdim : k + 1 < finrank F (ι → F) := by simpa using hk
  have h0 : L x.val ^ k = 0 := by rw [← map_pow, hpow, map_zero]
  have hne : 1 < finrank F (LinearMap.ker (L x.val)) := by
    by_contra! h
    exact obstruction (L x.val) k hdim h0 (by omega) ((Submodule.finrank_mono inf_le_left).trans h)
  let σ := (Matrix.transposeLinearEquiv ι ι F F).toLinearMap
  let tr := Matrix.traceLinearMap ι F F
  have htr (a : Matrix ι ι F) (h : ∀ c : Matrix ι ι F, tr (a * c) = 0) : a = 0 := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro c
    rw [zero_mul, Matrix.trace_zero]
    exact h c
  obtain ⟨h,f,hh,hf,_,hxf,hhx,hhf⟩ := skewTriple b σ tr hb Matrix.transpose_mul
    Matrix.transpose_transpose (Or.inl hs) Matrix.trace_mul_comm
    (fun _ u => (Matrix.isNilpotent_trace_of_isNilpotent u).eq_zero) htr x.val hx
    ((hv _).mp x.property)
  obtain ⟨w,opp,small,idx,hbnd⟩ := SkewRank.weights b V hb hv 1 (by simpa using hs)
    (Or.inl rfl) x hx hne h f hh hf hxf hhx hhf
  have hn : IsNilpotent (L x.val) := hx.map L
  have h₁ : L x.val * L f - L f * L x.val = L h := by rw [← map_mul, ← map_mul, ← map_sub, hxf]
  have h₂ : L h * L x.val - L x.val * L h = (2 : F) • L x.val := by
    rw [← map_mul, ← map_mul, ← map_sub, hhx, map_smul]
  have h₃ : L h * L f - L f * L h = -((2 : F) • L f) := by
    rw [← map_mul, ← map_mul, ← map_sub, hhf, map_neg, map_smul]
  let d (j : ℤ) := finrank F ((L h).eigenspace (j : F))
  have hd : finrank F (LinearMap.ker (L x.val)) = d 0 + d 1 :=
    sl2Kernel (L x.val) (L h) (L f) hn h₁ h₂ h₃
  rw [hd] at hne
  refine lt_of_lt_of_le (strict (F := F) w d opp small idx hne ?_) hbnd
  intro hs₀ hs₁
  exact obstruction (L x.val) k hdim h0 (hd.trans_le hs₀)
    ((positive (L x.val) (L h) (L f) hn h₁ h₂ h₃).trans hs₁)

end Langlands.Endoscopy.Generic
