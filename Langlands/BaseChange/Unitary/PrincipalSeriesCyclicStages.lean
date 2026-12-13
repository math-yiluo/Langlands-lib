import Langlands.BaseChange.Unitary.PrincipalSeriesTwistedSeparation

/-! # Cyclic stages for a triangular Jacquet basis -/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.BaseChange.Unitary

section Stages

variable {ι : Type*} (s : ι → ι) (d : ℕ) (r : ι → ℕ)

/-- The sum of the positions of a label over a period, with repetitions. -/
def cyclicStage (i : ι) : ℕ := ∑ k ∈ Finset.range d, r (s^[k] i)

theorem cyclicStage_apply (i : ι) (hi : s^[d] i = i) :
    cyclicStage s d r (s i) = cyclicStage s d r i := by
  have h := Finset.sum_range_succ' (fun k => r (s^[k] i)) d
  rw [Finset.sum_range_succ, hi] at h
  exact Nat.add_right_cancel h.symm

variable {K E M : Type*} [Field K] [AddCommGroup E] [Module K E]
  (b : Module.Basis ι K E) (J : Module.End K E) (ρ : M → Module.End K E)

theorem repr_apply_permuted (hs : Function.Injective s) (hJ : ∀ i, J (b i) = b (s i))
    (x : E) (i : ι) : b.repr (J x) (s i) = b.repr x i := by
  classical
  have hx : x ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    simp [hJ, Finsupp.single_apply, hs.eq_iff]
  | add x y _ _ hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | smul a x _ hx => simp [hx]
  | zero => simp

/-- If a map permutes a triangular basis and intertwines the operators with other
members of the family, averaging the positions preserves strict triangularity. -/
theorem mem_earlierSpan_cyclicStage (hd : 0 < d) (hs : Function.Injective s)
    (hJ : ∀ i, J (b i) = b (s i)) (θ : M → M) (hρ : ∀ t, J * ρ t = ρ (θ t) * J)
    (eigen : ι → M → K) (hr : ∀ i t, ρ t (b i) - eigen i t • b i ∈ earlierSpan b r i)
    (i : ι) (t : M) : ρ t (b i) - eigen i t • b i ∈ earlierSpan b (cyclicStage s d r) i := by
  classical
  have hstep (i j : ι) (hne : j ≠ i) (t : M) (hji : b.repr (ρ t (b i)) j ≠ 0) :
      ∀ k : ℕ, r (s^[k] j) < r (s^[k] i) := by
    intro k
    induction k generalizing i j t with
    | zero =>
      refine b.mem_span_image.mp (hr i t) ?_
      simpa [Finsupp.mem_support_iff, Finsupp.single_apply, hne, Ne.symm hne] using hji
    | succ k ih =>
      refine ih (s i) (s j) (hs.ne hne) (θ t) ?_
      rw [← hJ, ← Module.End.mul_apply, ← hρ, Module.End.mul_apply,
        repr_apply_permuted s b J hs hJ]
      exact hji
  refine b.mem_span_image.mpr ?_
  intro j hj
  have hne : j ≠ i := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hj) (repr_self_eq_zero_of_mem_earlierSpan b r (hr j t))
  have hji : b.repr (ρ t (b i)) j ≠ 0 := by
    simpa [Finsupp.mem_support_iff, Finsupp.single_apply, hne, Ne.symm hne] using hj
  exact Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hd.ne')
    (fun k _ => hstep i j hne t hji k)

end Stages

namespace PrincipalSeries.CyclicBorelAction

variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] {B : BorelData G} {σ : CyclicBorelAction B}
  {V : SmoothRep.{0, u, u} ℂ G} (A : σ.Intertwiner V)

/-- A triangular basis permuted exactly by the descended generator yields a permuted
grading even when its original positions are not invariant under the generator. -/
theorem hasPermutedJacquetGrading_of_basis (χ : B.UnramifiedCharacter) [Fintype B.W]
    (b : Module.Basis B.W ℂ (B.jacquet V)) (r : B.W → ℕ)
    (hJ : ∀ w, A.jacquetAction (b w) = b (σ.weyl w))
    (hr : ∀ w t, (B.jacquet V).ρ t (b w) -
      (((B.borel.halfModulus * χ.weylCharacter w) t : ℂˣ) : ℂ) • b w ∈ earlierSpan b r w) :
    σ.HasPermutedJacquetGrading χ A Finset.univ := by
  classical
  let e : B.W ≃ ↥(Finset.univ : Finset B.W) :=
    ⟨fun w => ⟨w, Finset.mem_univ _⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  let stage := cyclicStage σ.weyl σ.degree r
  refine ⟨fun _ _ => Finset.mem_univ _, A.jacquetAction, b.reindex e, fun w => stage w.val,
    A.isJacquetAction, fun w => ?_⟩
  have hpow (k : ℕ) : b (σ.weyl^[k] w.val) = (A.jacquetAction ^ k) (b w.val) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', pow_succ', Module.End.mul_apply, ← ih, hJ]
  have hper : σ.weyl^[σ.degree] w.val = w.val := by
    apply b.injective
    rw [hpow, A.isJacquetAction.pow_degree]
    rfl
  refine ⟨cyclicStage_apply _ _ _ _ hper, fun t => ?_, ?_⟩
  · rw [Module.Basis.reindex_apply]
    have h := mem_earlierSpan_cyclicStage σ.weyl σ.degree r b A.jacquetAction
      (B.jacquet V).ρ σ.degree_pos σ.weyl.injective hJ σ.torusAutomorphism
      A.isJacquetAction.mul_rho _ hr w.val t
    refine Submodule.span_mono (Set.image_subset_iff.mpr ?_) h
    intro v hv
    exact ⟨e v, hv, b.reindex_apply e (e v) |>.trans (congrArg b (e.symm_apply_apply v))⟩
  · rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    change A.jacquetAction (b w.val) - b (σ.weyl w.val) ∈ _
    rw [hJ, sub_self]
    exact Submodule.zero_mem _

/-- Nonzero lifts of the graded lines of an ordinary Weyl filtration give the required
grading when the generator permutes the lifts in the Jacquet module. -/
theorem hasPermutedJacquetGrading_of_filtration (χ : B.UnramifiedCharacter) [Fintype B.W]
    {n : ℕ} (e : Fin n ≃ B.W) (F : ObjectRepFiltration (B.jacquet V) n)
    (hgr : ∀ i, Nonempty ((F.gradedRepresentation i).ρ.Equiv
      (Langlands.characterRepresentation (B.borel.halfModulus * χ.weylCharacter (e i)))))
    (v : B.W → B.jacquet V) (hJ : ∀ w, A.jacquetAction (v w) = v (σ.weyl w))
    (hmem : ∀ i, v (e i) ∈ F.subrepresentation i.succ)
    (hne : ∀ i, v (e i) ∉ F.subrepresentation i.castSucc) :
    σ.HasPermutedJacquetGrading χ A Finset.univ := by
  classical
  let ψ := fun i => B.borel.halfModulus * χ.weylCharacter (e i)
  let E := fun i => (hgr i).some
  let p (i : Fin n) : (F.subrepresentation i.succ).toSubmodule →ₗ[ℂ] ℂ :=
    (E i).toLinearEquiv.toLinearMap.comp (F.gradedProjection i).hom.toLinearMap
  have hz (i : Fin n) (x : (F.subrepresentation i.succ).toSubmodule) :
      p i x = 0 ↔ x.val ∈ F.subrepresentation i.castSucc := by
    change (E i).toLinearEquiv ((F.gradedProjection i).hom x) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, ObjectRepFiltration.gradedProjection_eq_zero_iff]
  let S := fun k : ℕ => Submodule.span ℂ (v '' {w | (e.symm w).val < k})
  have hs (k : ℕ) (hk : k ≤ n) :
      (F.subrepresentation ⟨k, Nat.lt_succ_of_le hk⟩).toSubmodule ≤ S k := by
    induction k with
    | zero =>
      rw [show (⟨0, _⟩ : Fin (n + 1)) = 0 from Fin.ext rfl, F.subrepresentation_zero]
      exact bot_le
    | succ k ih =>
      let i : Fin n := ⟨k, hk⟩
      intro x hx
      let y : (F.subrepresentation i.succ).toSubmodule := ⟨x, hx⟩
      let z : (F.subrepresentation i.succ).toSubmodule := ⟨v (e i), hmem i⟩
      have hn : p i z ≠ 0 := fun h => hne i ((hz i z).mp h)
      let c := p i y / p i z
      have hl := (hz i (y - c • z)).mp (by rw [map_sub, map_smul, smul_eq_mul,
        div_mul_cancel₀ _ hn, sub_self])
      have hm : S k ≤ S (k + 1) := Submodule.span_mono (Set.image_mono fun w hw =>
        Nat.lt_succ_of_lt hw)
      have h1 : x - c • v (e i) ∈ S (k + 1) := hm (ih (Nat.le_of_lt hk) hl)
      have h2 : v (e i) ∈ S (k + 1) := Submodule.subset_span ⟨e i, by simp [i], rfl⟩
      exact (sub_add_cancel x (c • v (e i))) ▸ (S _).add_mem h1 ((S _).smul_mem c h2)
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    have ht := hs n le_rfl
    rw [show (⟨n, _⟩ : Fin (n + 1)) = Fin.last n from rfl, F.subrepresentation_last] at ht
    exact ht.trans (Submodule.span_mono (Set.image_subset_range _ _))
  obtain ⟨hfin, htr⟩ := F.trace_eq_sum_character ψ E 1
  have hd : Fintype.card B.W = Module.finrank ℂ (B.jacquet V) := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
    simp only [map_one, LinearMap.trace_one, Units.val_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at htr
    exact_mod_cast htr.symm
  let b := basisOfTopLeSpanOfCardEqFinrank v hspan hd
  have hb : ⇑b = v := coe_basisOfTopLeSpanOfCardEqFinrank v hspan hd
  refine hasPermutedJacquetGrading_of_basis A χ b (fun w => (e.symm w).val) (by rw [hb]; exact hJ) ?_
  intro w t
  obtain ⟨i, rfl⟩ := e.surjective w
  unfold earlierSpan
  simp only [hb, e.symm_apply_apply]
  let z : (F.subrepresentation i.succ).toSubmodule := ⟨v (e i), hmem i⟩
  let a := (F.subrepresentation i.succ).toRepresentation t z
  have ha : p i a = (ψ i t : ℂ) * p i z := by
    have he := Rep.hom_comm_apply (F.gradedProjection i) t z
    change (E i) ((F.gradedProjection i).hom a) = _
    rw [show (F.gradedProjection i).hom a = _ from he]
    exact LinearMap.congr_fun ((E i).isIntertwining' t) _
  exact hs i.val i.isLt.le ((hz i (a - (ψ i t : ℂ) • z)).mp (by
    rw [map_sub, map_smul, smul_eq_mul, ha, sub_self]))

end PrincipalSeries.CyclicBorelAction

end Langlands.BaseChange.Unitary
