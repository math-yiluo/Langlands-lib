import Langlands.Group.GL.PowerChamber
import Langlands.BaseChange.LeviNormDescent

/-! # Growth separation for block diagonal matrices -/

open Filter Topology
namespace Langlands.GeneralLinear.BlockShape
open BaseChange
universe u
namespace Growth

variable {K : Type u} [Field K] {n : ℕ} {B : BlockShape n}
local notation "G" => GeneralLinear n K
local notation "M" => Matrix (Fin n) (Fin n) K

private theorem blk (B : BlockShape n) (i : Fin B.length) (s : Fin (B.size i)) :
    B.coordinateBlock (B.index i s) = i :=
  congrArg Sigma.fst (B.indexEquiv.symm_apply_apply ⟨i,s⟩)

private theorem off {g : G} (hg : g ∈ B.leviSubgroup K) {p q : Fin n}
    (h : B.coordinateBlock p ≠ B.coordinateBlock q) : g p q = 0 := by
  obtain ⟨⟨i,s⟩, rfl⟩ := B.indexEquiv.surjective p
  obtain ⟨⟨j,t⟩, rfl⟩ := B.indexEquiv.surjective q
  exact (mem_leviSubgroup_iff_offBlock_eq_zero B g).mp hg i j s t
    (fun e => h ((blk B i s).trans (e.trans (blk B j t).symm)))

variable [TopologicalSpace K] [IsTopologicalRing K]
    {a : Fin B.length → Fin B.length → Kˣ} {i j : Fin B.length} {b : Kˣ}
    {x y g : GeneralLinear n K}

private theorem sum_zero {f : ℕ → Fin n → K}
    (h : ∀ p, Tendsto (fun k => f k p) atTop (𝓝 0)) :
    Tendsto (fun k => ∑ p, f k p) atTop (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum (f := fun p k => f k p) (a := fun _ => (0 : K))
      Finset.univ (fun p _ => h p))

private theorem right_mul (hx : B.Decays x i b) (g : G) {p : Fin n}
    (hp : B.coordinateBlock p = i) (q : Fin n) :
    Tendsto (fun k : ℕ => (b : K) ^ k * (x ^ k * g) p q) atTop (𝓝 0) := by
  change Tendsto (fun k : ℕ => (b : K) ^ k * ((x ^ k).val * g.val) p q) atTop (𝓝 0)
  simp only [Matrix.mul_apply, Finset.mul_sum]
  apply sum_zero
  intro t
  simpa only [zero_mul, mul_assoc] using (hx p hp t).mul_const (g t q)

private theorem conjugate (hx : B.Decays x i b) (hg : g ∈ B.leviSubgroup K) :
    B.Decays (g⁻¹ * x * g) i b := by
  intro p hp q
  have he (k : ℕ) : (g⁻¹ * x * g) ^ k = g⁻¹ * (x ^ k * g) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, pow_succ]; group
  simp only [he]
  change Tendsto (fun k : ℕ => (b : K) ^ k * ((g⁻¹).val * (x ^ k * g).val) p q) atTop (𝓝 0)
  simp only [Matrix.mul_apply, Finset.mul_sum]
  apply sum_zero
  intro t
  by_cases ht : B.coordinateBlock t = i
  · simpa only [mul_zero, mul_left_comm (b.val ^ _)] using
      (right_mul hx g ht q).const_mul (g⁻¹ p t)
  · have hz := off ((B.leviSubgroup K).inv_mem hg)
      (show B.coordinateBlock p ≠ B.coordinateBlock t from fun e => ht (e.symm.trans hp))
    simpa only [hz, zero_mul, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : K)) atTop (𝓝 0))

private theorem stable (hx : B.PowerChamber a x) (hg : g ∈ B.leviSubgroup K) :
    B.PowerChamber a (g⁻¹ * x * g) := by
  let h := B.leviSubgroup K
  refine ⟨h.mul_mem (h.mul_mem (h.inv_mem hg) hx.1) hg, fun i j hij => ?_⟩
  refine ⟨conjugate (hx.2 i j hij).1 hg, ?_⟩
  rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
  exact conjugate (hx.2 i j hij).2 hg

private theorem double_limit (hx : B.Decays x i b) (hy : B.Decays y j b⁻¹)
    (hyL : y ∈ B.leviSubgroup K) (g : G) {p q : Fin n}
    (hp : B.coordinateBlock p = i) (hq : B.coordinateBlock q = j) :
    Tendsto (fun k : ℕ => (x ^ k * g * y ^ k) p q) atTop (𝓝 0) := by
  change Tendsto (fun k : ℕ => ((x ^ k * g).val * (y ^ k).val) p q) atTop (𝓝 0)
  simp only [Matrix.mul_apply]
  apply sum_zero
  intro t
  by_cases ht : B.coordinateBlock t = j
  · have h := (right_mul hx g hp t).mul (hy t ht q)
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards with k
    dsimp
    rw [mul_mul_mul_comm, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  · have hz (k : ℕ) : (y ^ k) t q = 0 := off ((B.leviSubgroup K).pow_mem hyL k)
      (fun e => ht (e.trans hq))
    simp only [hz, mul_zero]
    exact tendsto_const_nhds

private theorem fixed_zero [T2Space K] (hx : B.Decays x i b)
    (hy : B.Decays y⁻¹ j b⁻¹) (hyL : y ∈ B.leviSubgroup K) (h : SemiconjBy g y x)
    {p q : Fin n} (hp : B.coordinateBlock p = i) (hq : B.coordinateBlock q = j) :
    g p q = 0 := by
  have ht := double_limit hx hy ((B.leviSubgroup K).inv_mem hyL) g hp hq
  have he (k : ℕ) : x ^ k * g * y⁻¹ ^ k = g := by
    rw [← (h.pow_right k).eq, inv_pow, mul_inv_cancel_right]
  simp only [he] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

private theorem transporter [T2Space K] (hx : B.PowerChamber a x)
    (hy : B.PowerChamber a y) (h : x * g = g * y) : g ∈ B.leviSubgroup K := by
  have h' : SemiconjBy g y x := h.symm
  rw [mem_leviSubgroup_iff_offBlock_eq_zero]
  intro i j s t hij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact fixed_zero (hx.2 i j hlt).1 (hy.2 i j hlt).2 hy.1 h' (blk B i s) (blk B j t)
  · apply fixed_zero (hx.2 j i hlt).2 _ ((B.leviSubgroup K).inv_mem hy.1)
      h'.inv_right (blk B i s) (blk B j t)
    rw [inv_inv, inv_inv]
    exact (hy.2 j i hlt).1

private theorem upper (hx : B.PowerChamber a x) (hg : g ∈ B.unipotentSubgroup K) :
    Tendsto (fun k : ℕ => (x ^ k * g * (x ^ k)⁻¹).val) atTop (𝓝 (1 : M)) := by
  have hu (k : ℕ) := (B.mem_unipotentSubgroup_iff K _).mp
    ((Subgroup.le_normalizer_iff.mp (B.leviSubgroup_le_normalizer_unipotentSubgroup K))
      (x ^ k) ((B.leviSubgroup K).pow_mem hx.1 k) g hg)
  apply tendsto_pi_nhds.mpr
  intro p
  apply tendsto_pi_nhds.mpr
  intro q
  obtain ⟨⟨i,s⟩, rfl⟩ := B.indexEquiv.surjective p
  obtain ⟨⟨j,t⟩, rfl⟩ := B.indexEquiv.surjective q
  change Tendsto (fun k : ℕ => (x ^ k * g * (x ^ k)⁻¹) (B.index i s) (B.index j t))
    atTop (𝓝 ((1 : M) (B.index i s) (B.index j t)))
  rw [Matrix.one_apply]
  by_cases he : i = j
  · subst j
    simp only [Function.Embedding.apply_eq_iff_eq]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun k => ((hu k).2 i s t).symm)
  rw [ite_eq_right (show B.index i s ≠ B.index j t from fun e =>
    he ((blk B i s).symm.trans ((congrArg B.coordinateBlock e).trans (blk B j t))))]
  rcases lt_or_gt_of_ne he with h | h
  · simpa only [inv_pow] using double_limit (hx.2 i j h).1 (hx.2 i j h).2
      ((B.leviSubgroup K).inv_mem hx.1) g (blk B i s) (blk B j t)
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun k =>
      ((B.mem_parabolic_iff K _).mp (hu k).1 i j s t h).symm)

private theorem contracts (hx : B.PowerChamber a x) (hg : g ∈ B.unipotentSubgroup K) :
    Tendsto (fun k : ℕ => x ^ k * g * (x ^ k)⁻¹) atTop (𝓝 1) := by
  rw [Units.isEmbedding_embedProduct.tendsto_nhds_iff, map_one]
  have h := upper hx ((B.unipotentSubgroup K).inv_mem hg)
  have h' : Tendsto (fun k : ℕ => ((x ^ k * g * (x ^ k)⁻¹)⁻¹).val) atTop (𝓝 (1 : M)) := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using h
  exact (upper hx hg).prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp h')

variable {d : Fin n → Kˣ} {D : GeneralLinear n K}

omit [TopologicalSpace K] [IsTopologicalRing K] in
private theorem diag_inv (hd : D.val = Matrix.diagonal (fun p => (d p : K))) :
    (D⁻¹).val = Matrix.diagonal (fun p => ((d p)⁻¹ : Kˣ).val) := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [hd, Matrix.diagonal_mul_diagonal]
  simp only [Units.mul_inv, Matrix.diagonal_one]

private theorem eigen_limit (hd : D.val = Matrix.diagonal (fun p => (d p : K)))
    (hx : B.Decays x i b) (h : SemiconjBy g D x) {p q : Fin n}
    (hp : B.coordinateBlock p = i) (hne : g p q ≠ 0) :
    Tendsto (fun k : ℕ => ((b * d q : Kˣ) : K) ^ k) atTop (𝓝 0) := by
  have ht := (right_mul hx g hp q).mul_const (g p q)⁻¹
  rw [zero_mul] at ht
  apply ht.congr'
  refine Eventually.of_forall fun k => ?_
  dsimp only
  rw [← (h.pow_right k).eq]
  change (b : K) ^ k * (g.val * (D ^ k).val) p q * (g p q)⁻¹ = _
  rw [Units.val_pow_eq_pow_val, hd, Matrix.diagonal_pow, Matrix.mul_diagonal,
    Pi.pow_apply, Units.val_mul, mul_pow]
  rw [mul_comm (g p q), mul_assoc, mul_assoc, mul_inv_cancel₀ hne, mul_one]

private theorem entry_band (hd : D.val = Matrix.diagonal (fun p => (d p : K)))
    (hx : B.PowerChamber a x) (h : SemiconjBy g D x) (p q : Fin n) (hne : g p q ≠ 0) :
    B.PowerBand a (B.coordinateBlock p) (d q) :=
  ⟨fun _ hj => eigen_limit hd (hx.2 _ _ hj).1 h rfl hne,
    fun _ hj => eigen_limit (d := fun t => (d t)⁻¹) (diag_inv hd)
      (hx.2 _ _ hj).2 h.inv_right rfl hne⟩

omit [IsTopologicalRing K] in
private theorem diag_decay (hd : D.val = Matrix.diagonal (fun p => (d p : K)))
    (h : ∀ p, B.coordinateBlock p = i →
      Tendsto (fun k : ℕ => ((b * d p : Kˣ) : K) ^ k) atTop (𝓝 0)) :
    B.Decays D i b := by
  intro p hp q
  simp only [Units.val_pow_eq_pow_val, hd, Matrix.diagonal_pow]
  by_cases he : p = q
  · subst q
    simpa only [Matrix.diagonal_apply_eq, Pi.pow_apply, Units.val_mul, mul_pow] using h p hp
  · simp only [Matrix.diagonal_apply_ne _ he, mul_zero]
    exact tendsto_const_nhds

private theorem diagonal_iff (hd : D.val = Matrix.diagonal (fun p => (d p : K))) :
    B.PowerChamber a D ↔ ∀ p, B.PowerBand a (B.coordinateBlock p) (d p) := by
  constructor
  · intro hx p
    apply entry_band hd hx (g := 1) (by show 1 * D = D * 1; simp) p p
    change (1 : M) p p ≠ 0
    simp
  intro h
  constructor
  · rw [mem_leviSubgroup_iff_offBlock_eq_zero]
    intro i j s t hij
    rw [hd]
    exact Matrix.diagonal_apply_ne _ (fun e =>
      hij ((blk B i s).symm.trans ((congrArg B.coordinateBlock e).trans (blk B j t))))
  intro i j hij
  constructor
  · apply diag_decay hd
    intro p hp
    subst i
    exact (h p).1 _ hij
  · apply diag_decay (d := fun t => (d t)⁻¹) (diag_inv hd)
    intro p hp
    subst j
    exact (h p).2 _ hij

omit [TopologicalSpace K] [IsTopologicalRing K] in
private theorem nonzero_perm (g : G) : ∃ σ : Equiv.Perm (Fin n), ∀ p, g p (σ p) ≠ 0 := by
  have hg := Matrix.GeneralLinearGroup.det_ne_zero g
  rw [Matrix.det_apply] at hg
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  have hn : ∏ i, g (σ i) i ≠ 0 := fun h => hσ (by rw [h, smul_zero])
  refine ⟨σ.symm, fun p => ?_⟩
  simpa only [Equiv.apply_symm_apply] using (Finset.prod_ne_zero_iff.mp hn (σ.symm p)
    (Finset.mem_univ _))

end Growth

open Growth

/-- Scaled decay detects the Levi blocks, including on a diagonalized element. -/
theorem powerChamber : PowerChamberStatement.{u} := by
  intro K _ _ _ _ n B a
  constructor
  · intro x hx
    exact ⟨fun _ hg => stable hx hg, fun _ hy _ h => transporter hx hy h,
      fun _ hv => contracts hx hv⟩
  intro d D hd
  refine ⟨diagonal_iff hd, ?_⟩
  intro x hx g h
  have hb := entry_band hd hx (g := g) h.symm
  obtain ⟨σ, hσ⟩ := nonzero_perm g
  exact ⟨hb, σ, fun p => hb p (σ p) (hσ p)⟩

end Langlands.GeneralLinear.BlockShape
