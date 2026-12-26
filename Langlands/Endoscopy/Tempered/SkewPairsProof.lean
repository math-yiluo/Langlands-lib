import Langlands.Endoscopy.Tempered.SkewPairsStatement

/-! # Extracting alternating planes by rank-nullity -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Matrix Module Submodule
namespace SkewPairs

variable {F ι : Type*} [Field F] [Fintype ι] {A : Matrix ι ι F} {k : ℕ}

private theorem skew (h : Aᵀ = -A) (x y : ι → F) : x ⬝ᵥ A *ᵥ y = -(y ⬝ᵥ A *ᵥ x) := by
  rw [← dotProduct_transpose_mulVec A y x, h, neg_mulVec, dotProduct_neg]

private def Standard (A : Matrix ι ι F) (u : Fin k × Bool → ι → F) : Prop :=
  ∀ i j b c, u (i,b) ⬝ᵥ A *ᵥ u (j,c) =
    if i = j ∧ b ≠ c then (if b then -1 else 1) else 0

private def coords (A : Matrix ι ι F) (u : Fin k × Bool → ι → F) :
    (ι → F) →ₗ[F] (Fin k × Bool → F) where
  toFun x i := u i ⬝ᵥ A *ᵥ x
  map_add' x y := by ext; simp [mulVec_add, dotProduct_add]
  map_smul' c x := by ext; simp [mulVec_smul, dotProduct_smul]

private theorem split {u : Fin k × Bool → ι → F} (hu : Standard A u) :
    span F (Set.range u) ⊔ (coords A u).ker = ⊤ ∧
    2 * k + finrank F (coords A u).ker = Fintype.card ι := by
  let T := coords A u
  let S := span F (Set.range u)
  have h : S.map T = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun F (Fin k × Bool)).span_eq]
    apply span_le.mpr
    rintro _ ⟨⟨j,c⟩, rfl⟩
    rw [Pi.basisFun_apply]
    cases c
    · refine ⟨u (j,true), subset_span ⟨_,rfl⟩, ?_⟩
      funext ⟨i,b⟩
      cases b <;> simp [T, coords, hu i j, Pi.single_apply]
    · refine ⟨-u (j,false), S.neg_mem (subset_span ⟨_,rfl⟩), ?_⟩
      rw [map_neg]
      funext ⟨i,b⟩
      cases b <;> simp [T, coords, hu i j, Pi.single_apply]
      split <;> simp
  have hs (z : Fin k × Bool → F) : ∃ x ∈ S, T x = z := (h.ge (mem_top (x := z)))
  constructor
  · apply top_unique
    intro x _
    obtain ⟨y,hy,he⟩ := hs (T x)
    exact mem_sup.mpr ⟨y, hy, x - y, LinearMap.mem_ker.mpr (by rw [map_sub, he, sub_self]),
      add_sub_cancel ..⟩
  · have hr : T.range = ⊤ := LinearMap.range_eq_top.mpr fun z =>
      let ⟨x,_,hx⟩ := hs z; ⟨x,hx⟩
    have hd := T.finrank_range_add_finrank_ker
    rw [hr, finrank_top, finrank_pi, finrank_pi, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, mul_comm k] at hd
    exact hd

private theorem nextPair [DecidableEq ι] {u : Fin k × Bool → ι → F} (hu : Standard A u)
    (hr : 2 * k < A.rank) :
    ∃ x ∈ (coords A u).ker, ∃ y ∈ (coords A u).ker, x ⬝ᵥ A *ᵥ y ≠ 0 := by
  by_contra! h
  obtain ⟨hs, hd⟩ := split hu
  have hk : (coords A u).ker ≤ A.mulVecLin.ker := by
    intro y hy
    let l : (ι → F) →ₗ[F] F :=
      { toFun := fun x => x ⬝ᵥ A *ᵥ y
        map_add' := fun _ _ => add_dotProduct ..
        map_smul' := fun _ _ => smul_dotProduct .. }
    have hh : ⊤ ≤ l.ker := by
      rw [← hs]
      refine sup_le (span_le.mpr ?_) (fun x hx => LinearMap.mem_ker.mpr (h x hx y hy))
      rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp hy) i)
    apply LinearMap.mem_ker.mpr
    funext i
    have hi : Pi.single i 1 ⬝ᵥ A *ᵥ y = 0 := LinearMap.mem_ker.mp (hh mem_top)
    rw [single_one_dotProduct] at hi
    exact hi
  have hm := Submodule.finrank_mono hk
  have ha := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at ha
  change 2 * k < finrank F A.mulVecLin.range at hr
  omega

private theorem extract [DecidableEq ι] [CharZero F] (ha : Aᵀ = -A)
    (hr : 2 * k ≤ A.rank) : ∃ u : Fin k × Bool → ι → F, Standard A u := by
  induction k with
  | zero => exact ⟨fun p => Fin.elim0 p.1, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih (by omega)
    obtain ⟨x,hx,y,hy,hxy⟩ := nextPair hu (by omega)
    let z := (x ⬝ᵥ A *ᵥ y)⁻¹ • y
    have hz := (coords A u).ker.smul_mem (x ⬝ᵥ A *ᵥ y)⁻¹ hy
    have hxz : x ⬝ᵥ A *ᵥ z = 1 := by
      unfold z
      rw [mulVec_smul, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hxy]
    have h0 (w : ι → F) : w ⬝ᵥ A *ᵥ w = 0 := by
      have h := skew ha w w
      apply (mul_eq_zero.mp (show 2 * (w ⬝ᵥ A *ᵥ w) = 0 from by
        rw [two_mul, ← sub_neg_eq_add, ← h, sub_self])).resolve_left two_ne_zero
    let v := fun b : Bool => if b then z else x
    have hv (b : Bool) (j : Fin k × Bool) : u j ⬝ᵥ A *ᵥ v b = 0 := by
      cases b
      · exact congrFun (LinearMap.mem_ker.mp hx) j
      · exact congrFun (LinearMap.mem_ker.mp hz) j
    refine ⟨fun p => Fin.cases (v p.2) (fun i => u (i,p.2)) p.1, ?_⟩
    intro i j b c
    cases i using Fin.cases <;> cases j using Fin.cases
    · cases b <;> cases c <;> simp [v, h0, hxz, skew ha z x]
    · simp [skew ha (v b), hv, Ne.symm (Fin.succ_ne_zero _)]
    · simp [hv]
    · simp [hu _ _]

end SkewPairs

open SkewPairs

theorem skewPairs : SkewPairsStatement := by
  intro F _ _ ι _ _ m e A ha hr
  obtain ⟨u,hu⟩ := extract ha hr
  obtain ⟨hs,hd⟩ := split hu
  let K := (coords A u).ker
  have hk : finrank F K = 2 := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
      Fintype.card_bool] at hd
    unfold K
    omega
  let w : Basis Bool F K := (finBasisOfFinrankEq F K hk).reindex
    (Fintype.equivFinOfCardEq Fintype.card_bool).symm
  let v : Option (Fin m) × Bool → ι → F := fun p =>
    p.1.elim (w p.2).val (fun i => u (i,p.2))
  let g : Matrix ι ι F := Matrix.of fun i j => v (e.symm j) i
  have hv (p) : g.col (e p) = v p := by
    funext i
    change v (e.symm (e p)) i = _
    rw [e.symm_apply_apply]
  have hg : IsUnit g := by
    apply mulVec_surjective_iff_isUnit.mp
    apply mulVec_surjective_iff_rank_eq_card.mpr
    have he : span F (Set.range g.col) = ⊤ := by
      apply top_unique
      rw [← hs]
      apply sup_le
      · apply span_le.mpr
        rintro _ ⟨⟨i,b⟩,rfl⟩
        exact subset_span ⟨e (some i,b), hv _⟩
      · have hw : ⊤ ≤ (span F (Set.range g.col)).comap K.subtype := by
          rw [← w.span_eq]
          apply span_le.mpr
          rintro _ ⟨b,rfl⟩
          exact subset_span ⟨e (none,b),hv _⟩
        intro x hx
        exact hw (mem_top (x := (⟨x,hx⟩ : K)))
    rw [rank_eq_finrank_span_cols, he, finrank_top, finrank_pi]
  have hpair (p q) : (gᵀ * A * g) (e p) (e q) = v p ⬝ᵥ A *ᵥ v q := by
    rw [← hv, ← hv, dotProduct_mulVec]
    rfl
  have hw (i : Fin m × Bool) (b : Bool) : u i ⬝ᵥ A *ᵥ (w b).val = 0 :=
    congrFun (LinearMap.mem_ker.mp (w b).property) i
  refine ⟨g,hg,?_,?_⟩
  · intro j k hj b c
    rw [hpair]
    cases j <;> cases k
    · exact (hj rfl).elim
    · rw [skew ha]
      simp [v, hw]
    · exact hw _ _
    · simp only [ne_eq, Option.some.injEq] at hj
      simp [v, hu _ _, hj]
  · intro j
    rw [hpair]
    simpa [v] using hu j j false true

end Langlands.Endoscopy.Tempered
