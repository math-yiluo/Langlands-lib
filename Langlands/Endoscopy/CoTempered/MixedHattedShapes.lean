import Langlands.Endoscopy.CoTempered.MixedExpansion
import Langlands.Endoscopy.Parameter.ArthurBlocksProof
import Langlands.Endoscopy.Parameter.TensorBlocksProof
import Langlands.Endoscopy.Parameter.BlockConjugacy

/-! # Presentations of the associated L-parameters of tensor blocks -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure Matrix

universe u w

namespace MixedHattedShapes

variable {W : Type w}

/-- The weight strings of the blocks `τ ⊠ S_a ⊠ S_c` of Arthur length `c`, recorded by
triples `(label, a, c)`: the `c` blocks with doubled twists `c - 1 - 2j` and Deligne
length `a`. -/
def tripleStrings (z : W × ℕ × ℕ) : Multiset (W × ℤ × ℕ) :=
  (Finset.univ : Finset (Fin z.2.2)).val.map fun j : Fin z.2.2 =>
    (z.1, (z.2.2 : ℤ) - 1 - 2 * (j : ℕ), z.2.1)

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- **Arthur blocks.** If `ψ` is conjugate to a block-diagonal sum of blocks
`ρ (b i) ⊠ S_(a i) ⊠ S_(c i)`, its associated L-parameter is presented on the weight
strings of the triples `(b i, a i, c i)`. -/
theorem shape_of_arthurBlocks {m : W → ℕ} (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b))
    {n' r : ℕ} (ψ : ARep nonarchimedean (weilSubgroup F E) n') (b : Fin r → W) (a c : Fin r → ℕ+)
    (e : (Σ i, (Fin (m (b i)) × Fin (a i)) × Fin (c i)) ≃ Fin n') (g : ComplexGL n')
    (hψ : ∀ t, (g : Matrix (Fin n') (Fin n') ℂ) * (ψ.val t).val =
      Matrix.reindex e e (Matrix.blockDiagonal' fun i => arthurBlock (ρ (b i)) (a i) (c i) t) *
        (g : Matrix (Fin n') (Fin n') ℂ)) :
    InitialFamilyShape F E (associatedArtinRep ψ) ρ
      ((Finset.univ.val.map fun i => (b i, (a i : ℕ), (c i : ℕ))).bind tripleStrings) := by
  let σ : Fin (Fintype.card (Σ i, Fin (c i))) ≃ Σ i, Fin (c i) :=
    (Fintype.equivFin (Σ i, Fin (c i))).symm
  obtain ⟨e', he'⟩ := arthurBlocks F E ψ (fun i => ρ (b i)) a c e g hψ σ
  refine ⟨_, fun k => b (σ k).1, fun k => ((c (σ k).1 : ℕ) : ℤ) - 1 - 2 * ((σ k).2 : ℕ),
    fun k => a (σ k).1, e', g, ?_, he'⟩
  let f : (Σ i, Fin (c i)) → W × ℤ × ℕ := fun x =>
    (b x.1, ((c x.1 : ℕ) : ℤ) - 1 - 2 * (x.2 : ℕ), (a x.1 : ℕ))
  change _ = Finset.univ.val.map (f ∘ σ)
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv, ← Finset.univ_sigma_univ]
  change _ = Multiset.map f ((Finset.univ : Finset (Fin r)).val.bind fun i =>
    (Finset.univ : Finset (Fin (c i))).val.map (Sigma.mk i))
  rw [Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun i _ => ?_
  rw [Multiset.map_map]
  rfl

/-- The weight strings of triples `(b, 1, c)` with Deligne dimension one give `initialStrings`. -/
theorem bind_tripleStrings_one (φ : Multiset (W × ℕ)) :
    (φ.map fun z => (z.1, 1, z.2)).bind tripleStrings = initialStrings φ := by
  rw [Multiset.bind_map]
  rfl

/-- Blocks of length zero contribute nothing to `initialStrings`. -/
theorem initialStrings_filter_pos (φ : Multiset (W × ℕ)) :
    initialStrings (φ.filter fun z => 0 < z.2) = initialStrings φ := by
  have h0 : initialStrings (φ.filter fun z => ¬0 < z.2) = 0 := by
    rw [initialStrings, ← Multiset.bind_zero (Multiset.filter (fun z : W × ℕ => ¬0 < z.2) φ)]
    refine Multiset.bind_congr fun z hz => ?_
    have h0 : z.2 = 0 := by
      have := (Multiset.mem_filter.mp hz).2
      omega
    have : IsEmpty (Fin z.2) := by rw [h0]; infer_instance
    rw [Finset.univ_eq_empty, Finset.empty_val, Multiset.map_zero]
  have hadd : ∀ s t : Multiset (W × ℕ), initialStrings (s + t) = initialStrings s + initialStrings t :=
    fun s t => Multiset.add_bind _ _ _
  conv_rhs => rw [← Multiset.filter_add_not (fun z : W × ℕ => 0 < z.2) φ]
  rw [hadd, h0, add_zero]

/-- **The `arthur` presentation.** -/
theorem arthur_shape {m : W → ℕ} (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b))
    (φ : Multiset (W × ℕ)) (c₀ : W) (l : ℕ)
    {n' r : ℕ} (ψ : ARep nonarchimedean (weilSubgroup F E) n') (b : Fin r → W) (a c : Fin r → ℕ+)
    (e : (Σ i, (Fin (m (b i)) × Fin (a i)) × Fin (c i)) ≃ Fin n') (g : ComplexGL n')
    (hψ : ∀ t, (g : Matrix (Fin n') (Fin n') ℂ) * (ψ.val t).val =
      Matrix.reindex e e (Matrix.blockDiagonal' fun i => arthurBlock (ρ (b i)) (a i) (c i) t) *
        (g : Matrix (Fin n') (Fin n') ℂ))
    (hm : Finset.univ.val.map (fun i => (b i, (a i : ℕ), (c i : ℕ))) =
      (φ.filter fun z => 0 < z.2).map (fun z => (z.1, 1, z.2)) + {(c₀, 2, l)}) :
    InitialFamilyShape F E (associatedArtinRep ψ) ρ
      (initialStrings φ + MixedGamma.mixedStrings c₀ l) := by
  have h := shape_of_arthurBlocks ρ ψ b a c e g hψ
  rwa [hm, Multiset.add_bind, Multiset.singleton_bind, bind_tripleStrings_one,
    initialStrings_filter_pos] at h

/-- Exchange of the Deligne and Arthur coordinates of a tensor block. -/
def swapCoords (h a b : ℕ) : (Fin h × Fin b) × Fin a ≃ (Fin h × Fin a) × Fin b where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun x := ((x.1.1, x.2), x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Swapping a representation conjugate to `τ ⊠ S_a ⊠ S_b` gives one conjugate to
`τ ⊠ S_b ⊠ S_a`. -/
theorem simConj_swapRep {N h : ℕ} {A : ARep nonarchimedean (weilSubgroup F E) N}
    {τ : LRep nonarchimedean (weilSubgroup F E) h} {a b : ℕ+}
    (hA : SimConj (fun t => (A.val t).val) (arthurBlock τ a b)) :
    SimConj (fun t => ((swapRep A).val t).val) (arthurBlock τ b a) := by
  obtain ⟨e, P, hP⟩ := hA
  refine ⟨(swapCoords h a b).trans e, P, fun t => ?_⟩
  have h₁ := hP ((t.1.1, t.2), t.1.2)
  have hM : Matrix.reindex ((swapCoords h a b).trans e) ((swapCoords h a b).trans e)
      (arthurBlock τ b a t) = Matrix.reindex e e (arthurBlock τ a b ((t.1.1, t.2), t.1.2)) := by
    ext x y
    change arthurBlock τ b a t (((swapCoords h a b).trans e).symm x)
        (((swapCoords h a b).trans e).symm y) =
      arthurBlock τ a b ((t.1.1, t.2), t.1.2) (e.symm x) (e.symm y)
    simp only [Equiv.symm_trans_apply, arthurBlock, swapCoords, Equiv.coe_fn_symm_mk]
    ring
  rw [hM]
  exact h₁

/-- A single block as a block-diagonal sum over `Fin 1`. -/
theorem simConj_single {X : Type*} {N : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {A : X → Matrix (Fin N) (Fin N) ℂ} {B : X → Matrix n n ℂ} (h : SimConj A B) :
    ∃ (e : (Σ _ : Fin 1, n) ≃ Fin N) (g : ComplexGL N), ∀ t,
      (g : Matrix (Fin N) (Fin N) ℂ) * A t =
        Matrix.reindex e e (Matrix.blockDiagonal' fun _ : Fin 1 => B t) *
          (g : Matrix (Fin N) (Fin N) ℂ) := by
  obtain ⟨e, P, hP⟩ := h
  refine ⟨(Equiv.uniqueSigma fun _ : Fin 1 => n).trans e, P, fun t => ?_⟩
  rw [hP t]
  congr 1

/-- **The `swap` presentation.** -/
theorem swap_shape {m : W → ℕ} (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b))
    (c₀ : W) (l : ℕ+) {N : ℕ} (A : ARep nonarchimedean (weilSubgroup F E) N)
    (hA : SimConj (fun t => (A.val t).val) (arthurBlock (ρ c₀) l 2)) :
    InitialFamilyShape F E (associatedArtinRep (swapRep A)) ρ
      (MixedGamma.mixedStrings c₀ l) := by
  obtain ⟨e, g, hg⟩ := simConj_single (simConj_swapRep hA)
  have h := shape_of_arthurBlocks ρ (swapRep A) (fun _ : Fin 1 => c₀) (fun _ => 2) (fun _ => l)
    e g hg
  rwa [Finset.univ_unique, Finset.singleton_val, Multiset.map_singleton,
    Multiset.singleton_bind] at h

/-! ### The diagonal restriction of `τ ⊠ S_a ⊠ S_b` -/

/-- The blocks of the diagonal restriction, indexed by `Fin (a * b)`. -/
def diagIndex (h a b : ℕ) : (Σ _ : Fin (a * b), Fin h × Fin 1) ≃ (Fin h × Fin a) × Fin b where
  toFun x := ((x.2.1, (finProdFinEquiv.symm x.1).1), (finProdFinEquiv.symm x.1).2)
  invFun y := ⟨finProdFinEquiv (y.1.2, y.2), (y.1.1, 0)⟩
  left_inv := by
    rintro ⟨i, u, v⟩
    simp only [Prod.mk.eta, Equiv.apply_symm_apply, Fin.fin_one_eq_zero v]
  right_inv := by
    rintro ⟨⟨u, j⟩, k⟩
    simp only [Equiv.symm_apply_apply]

/-- The doubled twist of the block `(j, k)`: the sum of the weights of `S_a` and `S_b`. -/
def diagTwist (a b : ℕ) (i : Fin (a * b)) : ℤ :=
  ((a : ℤ) - 1 - 2 * ((finProdFinEquiv.symm i).1 : ℕ)) +
    ((b : ℤ) - 1 - 2 * ((finProdFinEquiv.symm i).2 : ℕ))

/-- The associated L-parameter of `diagonalA A`, for `A` conjugate to `τ ⊠ S_a ⊠ S_b`, is
conjugate to the sum of the blocks `τ |·|^((a-1-2j)+(b-1-2k))/2` of Deligne length one. -/
theorem diagonal_family {N h : ℕ} (A : ARep nonarchimedean (weilSubgroup F E) N)
    (τ : LRep nonarchimedean (weilSubgroup F E) h) (a b : ℕ+)
    (hA : SimConj (fun t => (A.val t).val) (arthurBlock τ a b)) :
    ∃ (e : (Σ _ : Fin ((a : ℕ) * b), Fin h × Fin ((1 : ℕ+) : ℕ)) ≃ Fin N) (g : ComplexGL N),
      ∀ t, (g : Matrix (Fin N) (Fin N) ℂ) * ((associatedArtinRep (diagonalA A)).val t).val =
        Matrix.reindex e e (blockFamily F E (fun _ => τ) (diagTwist a b) (fun _ => 1) t) *
          (g : Matrix (Fin N) (Fin N) ℂ) := by
  obtain ⟨e₀, P, hP⟩ := hA
  refine ⟨(diagIndex h a b).trans e₀, P, fun t => ?_⟩
  have h₁ := hP ((t.1, (artinNorm F E).diagonal t.1), (artinNorm F E).diagonal t.1)
  refine h₁.trans ?_
  congr 1
  ext x y
  change arthurBlock τ a b ((t.1, (artinNorm F E).diagonal t.1), (artinNorm F E).diagonal t.1)
      (e₀.symm x) (e₀.symm y) =
    blockFamily F E (fun _ => τ) (diagTwist a b) (fun _ => 1) t
      ((diagIndex h a b).symm (e₀.symm x)) ((diagIndex h a b).symm (e₀.symm y))
  generalize e₀.symm x = u
  generalize e₀.symm y = v
  obtain ⟨⟨i, j⟩, k⟩ := u
  obtain ⟨⟨i', j'⟩, k'⟩ := v
  have hs : ((artinNorm F E).half t.1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ((artinNorm F E).positive t.1)).ne'
  have hbd : ∀ (K K' : Fin ((a : ℕ) * b)) (u v : Fin h × Fin ((1 : ℕ+) : ℕ)),
      blockFamily F E (fun _ => τ) (diagTwist a b) (fun _ => 1) t ⟨K, u⟩ ⟨K', v⟩ =
        if K = K' then blockEntry F E τ (diagTwist a b K) 1 t u v else 0 := by
    intro K K' u v
    by_cases hK : K = K'
    · subst hK
      simp only [ite_true]
      exact Matrix.blockDiagonal'_apply_eq _ _ _ _
    · simp only [hK, ite_false]
      exact Matrix.blockDiagonal'_apply_ne _ _ _ hK
  refine Eq.trans ?_
    (hbd (finProdFinEquiv (j, k)) (finProdFinEquiv (j', k')) (i, 0) (i', 0)).symm
  simp only [arthurBlock, ArthurBlocks.arthurEntry_diagonal]
  by_cases hjk : j = j' ∧ k = k'
  · obtain ⟨rfl, rfl⟩ := hjk
    simp only [ite_true, blockEntry, TensorBlocks.arthurEntry_one, diagTwist,
      Equiv.symm_apply_apply, mul_one, zpow_add₀ hs]
    ring
  · have hne : finProdFinEquiv (j, k) ≠ finProdFinEquiv (j', k') := by
      intro hc
      exact hjk (Prod.ext_iff.mp (finProdFinEquiv.injective hc))
    simp only [hne, ite_false]
    rcases not_and_or.mp hjk with hj | hk
    · simp only [hj, ite_false, mul_zero, zero_mul]
    · simp only [hk, ite_false, mul_zero]

/-- Splitting a product with `Fin 2`. -/
theorem univ_prod_two_map {α : Type*} (a : ℕ) (g : Fin a × Fin 2 → α) :
    (Finset.univ : Finset (Fin a × Fin 2)).val.map g =
      (Finset.univ : Finset (Fin a)).val.map (fun j => g (j, 0)) +
        (Finset.univ : Finset (Fin a)).val.map (fun j => g (j, 1)) := by
  change ((Finset.univ : Finset (Fin a)).val.bind fun j =>
    (Finset.univ : Finset (Fin 2)).val.map (Prod.mk j)).map g = _
  have h2 : (Finset.univ : Finset (Fin 2)).val = 0 ::ₘ {1} := rfl
  rw [Multiset.map_bind, h2]
  simp only [Multiset.map_cons, Multiset.map_singleton]
  rw [Multiset.bind_cons, Multiset.bind_singleton]

/-- `S_(n+1) ⊗ S_2 = S_(n+2) ⊕ S_n` on the diagonal torus. -/
theorem diag_strings (c₀ : W) (n : ℕ) :
    (Finset.univ : Finset (Fin ((n + 1) * 2))).val.map
        (fun i => (c₀, diagTwist (n + 1) 2 i, 1)) =
      initialStrings ({(c₀, n + 2)} + {(c₀, n)}) := by
  have hL : (Finset.univ : Finset (Fin ((n + 1) * 2))).val.map
        (fun i => (c₀, diagTwist (n + 1) 2 i, 1)) =
      (Finset.univ : Finset (Fin (n + 1))).val.map
          (fun j : Fin (n + 1) => (c₀, (n : ℤ) + 1 - 2 * (j : ℕ), 1)) +
        (Finset.univ : Finset (Fin (n + 1))).val.map
          (fun j : Fin (n + 1) => (c₀, (n : ℤ) - 1 - 2 * (j : ℕ), 1)) := by
    rw [← Multiset.map_univ_val_equiv finProdFinEquiv, Multiset.map_map, univ_prod_two_map]
    congr 1 <;> congr 1 <;> funext j <;>
      simp only [Function.comp_apply, diagTwist, Equiv.symm_apply_apply, Fin.val_zero,
        Fin.val_one, Prod.mk.injEq, true_and, and_true] <;> push_cast <;> ring
  have hR : initialStrings ({(c₀, n + 2)} + {(c₀, n)}) =
      (Finset.univ : Finset (Fin (n + 2))).val.map
          (fun j : Fin (n + 2) => (c₀, (n : ℤ) + 1 - 2 * (j : ℕ), 1)) +
        (Finset.univ : Finset (Fin n)).val.map
          (fun j : Fin n => (c₀, (n : ℤ) - 1 - 2 * (j : ℕ), 1)) := by
    rw [initialStrings, Multiset.add_bind, Multiset.singleton_bind, Multiset.singleton_bind]
    congr 1
    congr 1
    funext j
    simp only [Prod.mk.injEq, true_and, and_true]
    push_cast
    ring
  have h1 : (Finset.univ : Finset (Fin (n + 1))).val.map
        (fun j : Fin (n + 1) => (c₀, (n : ℤ) - 1 - 2 * (j : ℕ), 1)) =
      (Finset.univ : Finset (Fin n)).val.map
          (fun j : Fin n => (c₀, (n : ℤ) - 1 - 2 * (j : ℕ), 1)) + {(c₀, -(n : ℤ) - 1, 1)} := by
    rw [Fin.univ_val_map, Fin.univ_val_map, List.ofFn_succ', List.concat_eq_append,
      ← Multiset.coe_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    congr 2
    rw [show (n : ℤ) - 1 - 2 * n = -n - 1 by ring]
  have h2 : (Finset.univ : Finset (Fin (n + 2))).val.map
        (fun j : Fin (n + 2) => (c₀, (n : ℤ) + 1 - 2 * (j : ℕ), 1)) =
      (Finset.univ : Finset (Fin (n + 1))).val.map
          (fun j : Fin (n + 1) => (c₀, (n : ℤ) + 1 - 2 * (j : ℕ), 1)) +
        {(c₀, -(n : ℤ) - 1, 1)} := by
    rw [Fin.univ_val_map, Fin.univ_val_map, List.ofFn_succ', List.concat_eq_append,
      ← Multiset.coe_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    congr 2
    rw [show (n : ℤ) + 1 - 2 * ((n + 1 : ℕ) : ℤ) = -n - 1 by push_cast; ring]
  rw [hL, hR, h1, h2, ← add_assoc, add_right_comm]

/-- **The `diagonal` presentation.** -/
theorem diagonal_shape {m : W → ℕ} (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b))
    (c₀ : W) (d : ℕ) (hd : 2 ≤ d) {N : ℕ} (A : ARep nonarchimedean (weilSubgroup F E) N)
    (hA : SimConj (fun t => (A.val t).val) (arthurBlock (ρ c₀) (d - 1).toPNat' 2)) :
    InitialFamilyShape F E (associatedArtinRep (diagonalA A)) ρ
      (initialStrings ({(c₀, d)} + {(c₀, d - 2)})) := by
  obtain ⟨e, g, hg⟩ := diagonal_family A (ρ c₀) _ 2 hA
  refine ⟨_, fun _ => c₀, diagTwist _ 2, fun _ => 1, e, g, ?_, hg⟩
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hl : (((n + 2 - 1).toPNat' : ℕ+) : ℕ) = n + 1 := by
    rw [Nat.toPNat'_coe, ite_eq_left (by omega)]
    omega
  simp only [PNat.val_ofNat, Nat.add_sub_cancel]
  rw [hl]
  exact (diag_strings c₀ n).symm

end MixedHattedShapes

end Langlands.Endoscopy.CoTempered
