import Langlands.Endoscopy.CoTempered.MixedModels
import Langlands.Endoscopy.CoTempered.JacquetLambda
import Langlands.Endoscopy.CoTempered.InitialShapeSplit
import Langlands.Endoscopy.Parameter.ArthurBlocksProof

/-! # Proof of the tensor presentations for the smaller data of case (c) -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne

universe u g r i o w t v k a l s y z

namespace MixedModels

variable {W : Type w}

/-! ### Expansion of labels into Deligne length one -/

/-- The expansion of the label `(b, c, l)` into the `l` labels `(b, c + l - 1 - 2k, 1)`,
`k < l`, with positive Deligne length. -/
def expandP (z : W × ℤ × ℕ) : Multiset (W × ℤ × ℕ+) :=
  (Finset.univ : Finset (Fin z.2.2)).val.map fun k : Fin z.2.2 =>
    (z.1, expandedExponent z.2.1 z.2.2 k, 1)

theorem map_bind_expandP (Γ : Multiset (W × ℤ × ℕ)) :
    (Γ.bind expandP).map initialLabel = Γ.bind JacquetLambda.expand := by
  rw [Multiset.map_bind]
  refine Multiset.bind_congr fun z _ => ?_
  rw [expandP, Multiset.map_map]
  rfl

/-- The strings of the associated L-parameter of the block `b ⊠ S_a ⊠ S_e`, for
`z = (b, a, e)`: the `e` labels `(b, e - 1 - 2k, a)`, `k < e`. -/
def arthurStrings (z : W × ℕ × ℕ) : Multiset (W × ℤ × ℕ) :=
  (Finset.univ : Finset (Fin z.2.2)).val.map fun k : Fin z.2.2 =>
    (z.1, (z.2.2 : ℤ) - 1 - 2 * (k : ℕ), z.2.1)

section Blocks
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

theorem arthurEntry_one (x : SL₂) (i j : Fin ((1 : ℕ+) : ℕ)) :
    GlobalGL.arthurEntry 1 x i j = 1 := by
  have hi : (i : ℕ) = 0 := by have := i.isLt; simp at this; omega
  have hj : (j : ℕ) = 0 := by have := j.isLt; simp at this; omega
  simp [GlobalGL.arthurEntry, hi, hj]

/-- **Restriction of a shape to the Artin norm diagonal.** If `χ` has the shape `Γ`, then
`t ↦ χ (t.1, diag t.1)` is presented by the blocks of Deligne length one of the expansion of
`Γ`. -/
theorem diag_presents {M : ℕ} {m : W → ℕ} {χ : LRep nonarchimedean (weilSubgroup F E) M}
    {ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b)} {Γ : Multiset (W × ℤ × ℕ)}
    (h : InitialFamilyShape F E χ ρ Γ) :
    Presents (fun l : W × ℤ × ℕ+ => Fin (m l.1) × Fin l.2.2) (shapeBlock F E ρ)
      (fun t => (χ.val (t.1, (artinNorm F E).diagonal t.1)).val) (Γ.bind expandP) := by
  obtain ⟨r, b, c, d, e, g, rfl, hχ⟩ := h
  let v : (Σ i, Fin (d i)) → W × ℤ × ℕ+ := fun q =>
    (b q.1, expandedExponent (c q.1) (d q.1) q.2, 1)
  refine Presents.of_fintype v ?_ ?_
  · refine Multiset.map_injective initialLabel_injective ?_
    rw [map_bind_expandP, JacquetLambda.expand_family, Multiset.map_map]
    rfl
  · let f : (Σ q : Σ i, Fin (d i), Fin (m (b q.1)) × Fin ((1 : ℕ+) : ℕ)) ≃
        Σ i, Fin (m (b i)) × Fin (d i) :=
      (Equiv.sigmaCongrRight fun q : (Σ i, Fin (d i)) =>
          Equiv.prodUnique (Fin (m (b q.1))) (Fin 1)).trans
        ((Equiv.sigmaAssoc (fun i (_ : Fin (d i)) => Fin (m (b i)))).trans
          (Equiv.sigmaCongrRight fun i =>
            (Equiv.sigmaEquivProd (Fin (d i)) (Fin (m (b i)))).trans (Equiv.prodComm _ _)))
    refine ⟨f.trans e, g, fun t => ?_⟩
    rw [hχ (t.1, (artinNorm F E).diagonal t.1), ← reindex_reindex]
    congr 2
    rw [eq_reindex_iff]
    rintro ⟨⟨i, k⟩, x, u⟩ ⟨⟨j, l⟩, y, u'⟩
    have hne : ((artinNorm F E).half t.1 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ((artinNorm F E).positive t.1)).ne'
    show Matrix.blockDiagonal' (fun i => (blockEntry F E (ρ (b i)) (c i) (d i)
        (t.1, (artinNorm F E).diagonal t.1) :
          Matrix (Fin (m (b i)) × Fin (d i)) (Fin (m (b i)) × Fin (d i)) ℂ))
        ⟨i, (x, k)⟩ ⟨j, (y, l)⟩ =
      Matrix.blockDiagonal' (fun q => shapeBlock F E ρ (v q) t) ⟨⟨i, k⟩, (x, u)⟩
        ⟨⟨j, l⟩, (y, u')⟩
    by_cases hq : (⟨i, k⟩ : Σ i, Fin (d i)) = ⟨j, l⟩
    · obtain ⟨rfl, hkl⟩ := Sigma.mk.inj_iff.mp hq
      obtain rfl := eq_of_heq hkl
      rw [Matrix.blockDiagonal'_apply_eq]
      refine (Matrix.blockDiagonal'_apply_eq _ _ _ _).trans ?_
      simp only [shapeBlock, blockEntry, ArthurBlocks.arthurEntry_diagonal, ↓reduceIte,
        arthurEntry_one, v, mul_one]
      refine (mul_assoc _ _ _).trans ?_
      congr 1
      rw [← zpow_add₀ hne]
      congr 1
      unfold expandedExponent
      ring
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hq]
      by_cases hij : i = j
      · subst hij
        have hkl : k ≠ l := fun h => hq (by rw [h])
        refine (Matrix.blockDiagonal'_apply_eq _ _ _ _).trans ?_
        simp [blockEntry, ArthurBlocks.arthurEntry_diagonal, hkl]
      · exact Matrix.blockDiagonal'_apply_ne _ _ _ hij

/-- A block-diagonal matrix with a single block, read through `Equiv.uniqueSigma`. -/
theorem reindex_blockDiagonal'_unique {m : Fin 1 → Type} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] {n : Type} (M : ∀ i, Matrix (m i) (m i) ℂ)
    (τ : m default ≃ n) :
    Matrix.reindex ((Equiv.uniqueSigma m).trans τ) ((Equiv.uniqueSigma m).trans τ)
      (Matrix.blockDiagonal' M) = Matrix.reindex τ τ (M default) := by
  ext i j
  exact Matrix.blockDiagonal'_apply_eq M default (τ.symm i) (τ.symm j)

/-- **Shape of the associated L-parameter of a block-diagonal A-parameter.** If `ψ` is
conjugate to the block-diagonal sum of the blocks `ρ (b j) ⊠ S_(a j) ⊠ S_(e j)`, then its
associated L-parameter has the shape given by the strings `arthurStrings`. -/
theorem arthur_shape {N r : ℕ} {m : W → ℕ} (ψ : ARep nonarchimedean (weilSubgroup F E) N)
    (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b)) (b : Fin r → W) (a e : Fin r → ℕ+)
    (σ : (Σ j, (Fin (m (b j)) × Fin (a j)) × Fin (e j)) ≃ Fin N) (g : ComplexGL N)
    (hψ : ∀ t, (g : Matrix (Fin N) (Fin N) ℂ) * (ψ.val t).val =
      Matrix.reindex σ σ (Matrix.blockDiagonal' fun j => arthurBlock (ρ (b j)) (a j) (e j) t) *
        (g : Matrix (Fin N) (Fin N) ℂ)) :
    InitialFamilyShape F E (associatedArtinRep ψ) ρ
      ((Finset.univ.val.map fun j => (b j, (a j : ℕ), (e j : ℕ))).bind arthurStrings) := by
  let τ := (Fintype.equivFin (Σ j, Fin (e j))).symm
  obtain ⟨e', he'⟩ := arthurBlocks F E ψ (fun j => ρ (b j)) a e σ g hψ τ
  refine ⟨_, fun k => b (τ k).1, fun k => ((e (τ k).1 : ℕ) : ℤ) - 1 - 2 * ((τ k).2 : ℕ),
    fun k => a (τ k).1, e', g, ?_, he'⟩
  rw [Multiset.bind_map]
  have h1 : (Finset.univ.val.map fun k => (b (τ k).1,
      ((e (τ k).1 : ℕ) : ℤ) - 1 - 2 * ((τ k).2 : ℕ), ((a (τ k).1 : ℕ+) : ℕ))) =
      (Finset.univ.val.map τ).map (fun q : Σ j, Fin (e j) =>
        (b q.1, ((e q.1 : ℕ) : ℤ) - 1 - 2 * (q.2 : ℕ), ((a q.1 : ℕ+) : ℕ))) := by
    rw [Multiset.map_map]; rfl
  rw [h1, Multiset.map_univ_val_equiv]
  change _ = Multiset.map _ (Finset.univ.val.bind (fun i : Fin r =>
    (Finset.univ : Finset (Fin (e i))).val.map (Sigma.mk i)))
  rw [Multiset.map_bind]
  apply Multiset.bind_congr
  intro i _
  rw [Multiset.map_map]
  rfl

end Blocks

/-! ### Multiset identities -/

open JacquetLambda in
theorem expand_one (x : W) (c : ℤ) : expand (x, c, 1) = {(x, c, 1)} := by
  rw [expand_range]
  simp [expandedExponent]

open JacquetLambda in
theorem expand_two (x : W) (c : ℤ) : expand (x, c, 2) = {(x, c + 1, 1)} + {(x, c - 1, 1)} := by
  rw [expand_range, Multiset.range_succ, Multiset.range_succ, Multiset.range_zero,
    Multiset.map_cons, Multiset.map_cons, Multiset.map_zero, Multiset.cons_zero, add_comm,
    Multiset.singleton_add]
  congr 1
  · simp only [expandedExponent, Prod.mk.injEq, true_and, and_true]; push_cast; ring
  · congr 1; simp only [expandedExponent, Prod.mk.injEq, true_and, and_true]; push_cast; ring

open JacquetLambda in
/-- The strings of length one are unchanged by the expansion. -/
theorem initialStrings_bind_expand (X : Multiset (W × ℕ)) :
    (initialStrings X).bind expand = initialStrings X := by
  unfold initialStrings
  rw [Multiset.bind_assoc]
  refine Multiset.bind_congr fun z _ => ?_
  rw [Multiset.bind_map]
  exact (Multiset.bind_congr fun i _ => expand_one _ _).trans (Multiset.bind_singleton _ _)

/-- Blocks of length zero contribute no strings. -/
theorem initialStrings_filter_pos (X : Multiset (W × ℕ)) :
    initialStrings (X.filter fun z => 0 < z.2) = initialStrings X := by
  conv_rhs => rw [← Multiset.filter_add_not (fun z : W × ℕ => 0 < z.2) X]
  rw [initialStrings_add]
  have h0 : initialStrings (X.filter fun z => ¬ 0 < z.2) = 0 := by
    unfold initialStrings
    rw [Multiset.bind_congr (g := fun _ => (0 : Multiset (W × ℤ × ℕ))) ?_, Multiset.bind_zero]
    rintro ⟨w, l⟩ hz
    obtain rfl : l = 0 := by simpa using (Multiset.of_mem_filter hz)
    simp
  rw [h0, add_zero]

open JacquetLambda in
/-- The strings of `b ⊠ S_(n+2)` and `b ⊠ S_n` together are the two shifted copies of the
strings of `b ⊠ S_(n+1)`. -/
theorem two_strings (b : W) (n : ℕ) :
    (Multiset.range (n + 1)).map (fun i : ℕ => (b, (n : ℤ) + 1 - 2 * (i : ℤ), 1)) +
      (Multiset.range (n + 1)).map (fun i : ℕ => (b, (n : ℤ) - 1 - 2 * (i : ℤ), 1)) =
    initialStrings {(b, n + 2)} + initialStrings {(b, n)} := by
  rw [strings_single, strings_single]
  have hB : (Multiset.range (n + 1)).map (fun i : ℕ => (b, (n : ℤ) - 1 - 2 * (i : ℤ), 1)) =
      (b, -(n : ℤ) - 1, 1) ::ₘ
        (Multiset.range n).map (fun i : ℕ => (b, (n : ℤ) - 1 - 2 * (i : ℤ), 1)) := by
    rw [Multiset.range_succ, Multiset.map_cons]
    congr 1
    simp only [Prod.mk.injEq, true_and, and_true]
    ring
  have hA : (Multiset.range (n + 2)).map
      (fun i : ℕ => (b, ((n + 2 : ℕ) : ℤ) - 1 - 2 * (i : ℤ), 1)) =
      (b, -(n : ℤ) - 1, 1) ::ₘ
        (Multiset.range (n + 1)).map (fun i : ℕ => (b, (n : ℤ) + 1 - 2 * (i : ℤ), 1)) := by
    rw [Multiset.range_succ, Multiset.map_cons]
    congr 1
    · simp only [Prod.mk.injEq, true_and, and_true]; push_cast; ring
    · refine Multiset.map_congr rfl fun i _ => ?_
      simp only [Prod.mk.injEq, true_and, and_true]; push_cast; ring
  rw [hA, hB, Multiset.add_cons, Multiset.cons_add]

open JacquetLambda in
/-- The expansion of the strings of the mixed block `b ⊠ S₂ ⊠ S_(n+1)`. -/
theorem mixed_expand (b : W) (n : ℕ) :
    (MixedGamma.mixedStrings b (n + 1)).bind expand =
      initialStrings {(b, n + 2)} + initialStrings {(b, n)} := by
  have hm : MixedGamma.mixedStrings b (n + 1) = (Multiset.range (n + 1)).map
      (fun i : ℕ => (b, ((n + 1 : ℕ) : ℤ) - 1 - 2 * (i : ℤ), 2)) :=
    univ_map_fin (n + 1) (fun i : ℕ => (b, ((n + 1 : ℕ) : ℤ) - 1 - 2 * (i : ℤ), 2))
  rw [hm, Multiset.bind_map, ← two_strings]
  simp only [expand_two]
  rw [Multiset.bind_add, Multiset.bind_singleton, Multiset.bind_singleton]
  congr 1 <;> refine Multiset.map_congr rfl fun i _ => ?_ <;>
    (simp only [Prod.mk.injEq, true_and, and_true]; push_cast; ring)

open JacquetLambda in
/-- The expansion of the strings of `b ⊠ S_(n+1) ⊠ S₂` restricted to the diagonal. -/
theorem diag_expand (b : W) (n : ℕ) :
    (arthurStrings (b, n + 1, 2)).bind expand =
      initialStrings ({(b, n + 2)} + {(b, n)}) := by
  have h2 : arthurStrings (b, n + 1, 2) = (b, -1, n + 1) ::ₘ {(b, 1, n + 1)} := by
    rw [show arthurStrings (b, n + 1, 2) = (Multiset.range 2).map
        (fun k : ℕ => (b, ((2 : ℕ) : ℤ) - 1 - 2 * (k : ℤ), n + 1)) from
      univ_map_fin 2 (fun k : ℕ => (b, ((2 : ℕ) : ℤ) - 1 - 2 * (k : ℤ), n + 1)),
      Multiset.range_succ, Multiset.range_succ, Multiset.range_zero, Multiset.map_cons,
      Multiset.map_cons, Multiset.map_zero, Multiset.cons_zero]
    congr 1
  rw [initialStrings_add, ← two_strings, h2, Multiset.cons_bind, Multiset.singleton_bind,
    add_comm (expand (b, -1, n + 1)), expand_range, expand_range]
  congr 1 <;> refine Multiset.map_congr rfl fun i _ => ?_ <;>
    (simp only [expandedExponent, Prod.mk.injEq, true_and, and_true]; push_cast; ring)

open JacquetLambda in
/-- The strings of the blocks removed in case (c). -/
theorem strings_removed (b : W) (d s m : ℕ) :
    initialStrings (JacquetBlocks.removedA b (d + 2) (d + 2 + 2 * s) (m + 2)) =
      initialStrings (Multiset.replicate m (b, d)) +
        ((MixedGamma.mixedStrings b (d + 1)).bind expand +
          (m • JacquetGamma.twists b (((d + 2 : ℕ) : ℤ) - 1) 1 +
            JacquetGamma.twists b (((d + 2 : ℕ) : ℤ) - 1 + (s : ℤ)) (s + 1)).bind expand) := by
  have hm : m + 2 - 1 = m + 1 := by omega
  rw [JacquetBlocks.removedA, hm, initialStrings_add, strings_replicate, strings_replicate,
    mixed_expand, Multiset.add_bind, bind_nsmul,
    strings_top b d 0 (d + 2) 1 (by ring) rfl (((d + 2 : ℕ) : ℤ) - 1) (by push_cast; ring),
    strings_top b d s (d + 2 + 2 * s) (s + 1) rfl rfl (((d + 2 : ℕ) : ℤ) - 1 + s)
      (by push_cast; ring), succ_nsmul, nsmul_add]
  abel

variable [DecidableEq W]

/-- The ordinary blocks added in case (c): `extendC C Δ = Δ + addedC C`. -/
def addedC {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p) :
    Multiset (W × ℤ × ℕ) :=
  (C.m - 2) • JacquetGamma.twists C.ρ ((C.d : ℤ) - 1) 1 +
    JacquetGamma.twists C.ρ ((C.d : ℤ) - 1 + (((C.t - C.d) / 2 : ℕ) : ℤ)) ((C.t - C.d) / 2 + 1)

theorem extendC_eq {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p)
    (Δ : Multiset (W × ℤ × ℕ)) : MixedGamma.extendC C Δ = Δ + addedC C := by
  simp only [MixedGamma.extendC, addedC, add_assoc]

open JacquetLambda in
/-- **The strings in case (c).** -/
theorem strings_caseC {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p)
    (hm : 2 ≤ C.m) :
    initialStrings φ = initialStrings (MixedGamma.base C) +
      ((MixedGamma.mixedStrings C.ρ (C.d - 1)).bind expand + (addedC C).bind expand) := by
  have hr : JacquetBlocks.removedA C.ρ C.d C.t C.m ≤ φ :=
    JacquetBlocks.removedA_le rfl (C.mem C.t C.dt le_rfl C.parity)
  obtain ⟨d', hd⟩ : ∃ d', C.d = d' + 2 := ⟨C.d - 2, by have := C.hd; omega⟩
  obtain ⟨s, hs⟩ : ∃ s, C.t = d' + 2 + 2 * s :=
    ⟨(C.t - C.d) / 2, by have := C.dt; have := C.parity; omega⟩
  obtain ⟨m', hm'⟩ : ∃ m', C.m = m' + 2 := ⟨C.m - 2, by omega⟩
  have hk : (C.t - C.d) / 2 = s := by omega
  have hd1 : C.d - 1 = d' + 1 := by omega
  have hd2 : C.d - 2 = d' := by omega
  conv_lhs => rw [← tsub_add_cancel_of_le hr]
  rw [MixedGamma.base, initialStrings_add, initialStrings_add, add_assoc]
  congr 1
  rw [addedC, hk, hd1, hd2, hm', Nat.add_sub_cancel, hd, hs]
  exact strings_removed C.ρ d' s m'

end MixedModels

set_option maxHeartbeats 1600000 in
open MixedModels in
/-- **Tensor presentations for the smaller data of case (c).** -/
theorem mixedModels : MixedModelsStatement.{u,g,r,i,o,w,t,v,k,a,l,s,y,z} := by
  intro hcancel hDS hSS hMS V _ _ K B J Λ S R W _ ok c C hC x p N d I D' hD' hP hdim hρ1 htr hInf
    τ hτ1 hgl hline hψ n A hA
  -- The original Arthur parameter, through `StarShapeStatement`.
  have arthur0 : ∀ (dim : W → ℕ)
      (ρ : ∀ b, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (dim b)),
      dim = c.X.dim → (∀ b (y : SL₂), (ρ b).val (1, y) = 1) →
      (∀ j w, Matrix.trace ((ρ (c.blocks.label j)).val (w, 1)).val =
        Matrix.trace ((c.blocks.block j).φ.val (w, 1)).val) →
      InitialFamilyShape c.X.D.factors.F c.X.D.factors.E
        (associatedArtinRep c.X.D.factors.ψ₀) ρ (initialStrings c.X.φ₀) := by
    rintro dim ρ rfl h1 h2
    exact hSS hDS c.blocks hP ρ h1 h2
  have hA0 := arthur0 I.dim I.ρ hdim hρ1 htr
  have hS0 := (hMS c C hC I.b _ _ I.m I.τ I.pack I.φ I.ρ I.Δ I.coord).2.2.2.2
  let src : JacquetGamma.Family c.X.D.factors c.X.φ₀ (MixedGamma.extendC C I.Δ) :=
    ⟨τ, I.dim, I.ρ, hτ1, hρ1, hgl, hA0, hS0, hInf⟩
  have hd1 : (((C.d - 1).toPNat' : ℕ+) : ℕ) = C.d - 1 := by
    rw [Nat.toPNat'_coe, ite_eq_left_iff.mpr (fun h => by have := C.hd; omega)]
  obtain ⟨d', hd'⟩ : ∃ d', C.d = d' + 2 := ⟨C.d - 2, by have := C.hd; omega⟩
  -- The Arthur parameter `ψ₀'`.
  obtain ⟨r, b, a, e, σ, g, hψg, hmult⟩ := hψ
  have hArthur : InitialFamilyShape c.X.D.factors.F c.X.D.factors.E (associatedArtinRep I.ψ) I.ρ
      (initialStrings (MixedGamma.base C) + MixedGamma.mixedStrings C.ρ (C.d - 1)) := by
    have h := arthur_shape I.ψ I.ρ b a e σ g hψg
    rw [hmult, Multiset.add_bind, Multiset.singleton_bind, Multiset.bind_map] at h
    rw [← initialStrings_filter_pos]
    exact h
  -- The mixed block `A` on the hatted side.
  obtain ⟨e0, P0, hP0⟩ := hA
  have hdiag : InitialFamilyShape c.X.D.factors.F c.X.D.factors.E
      (associatedArtinRep (diagonalA A)) I.ρ
      (initialStrings ({(C.ρ, C.d)} + {(C.ρ, C.d - 2)})) := by
    have h := arthur_shape A I.ρ (fun _ : Fin 1 => C.ρ) (fun _ => (C.d - 1).toPNat')
      (fun _ => 2) ((Equiv.uniqueSigma (fun _ : Fin 1 =>
        (Fin (I.dim C.ρ) × Fin ((C.d - 1).toPNat' : ℕ)) × Fin ((2 : ℕ+) : ℕ))).trans e0) P0
      (fun t => (hP0 t).trans (by congr 1))
    have h' := (initialFamilyShape_iff_presents (associatedArtinRep (diagonalA A)) I.ρ _).mpr
      (diag_presents h)
    have h2 : C.d - 1 = d' + 1 := by omega
    have h3 : C.d - 2 = d' := by omega
    have h4 : ((2 : ℕ+) : ℕ) = 2 := rfl
    rw [map_bind_expandP, Finset.univ_unique, Finset.singleton_val, Multiset.map_singleton,
      Multiset.singleton_bind, hd1, h2, h4, diag_expand] at h'
    rw [h3, hd']
    exact h'
  have hswap : InitialFamilyShape c.X.D.factors.F c.X.D.factors.E
      (associatedArtinRep (swapRep A)) I.ρ (MixedGamma.mixedStrings C.ρ (C.d - 1)) := by
    let sw : (Fin (I.dim C.ρ) × Fin ((2 : ℕ+) : ℕ)) × Fin ((C.d - 1).toPNat' : ℕ) ≃
        (Fin (I.dim C.ρ) × Fin ((C.d - 1).toPNat' : ℕ)) × Fin ((2 : ℕ+) : ℕ) :=
      { toFun := fun x => ((x.1.1, x.2), x.1.2)
        invFun := fun x => ((x.1.1, x.2), x.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := arthur_shape (swapRep A) I.ρ (fun _ : Fin 1 => C.ρ) (fun _ => 2)
      (fun _ => (C.d - 1).toPNat') ((Equiv.uniqueSigma (fun _ : Fin 1 =>
        (Fin (I.dim C.ρ) × Fin ((2 : ℕ+) : ℕ)) × Fin ((C.d - 1).toPNat' : ℕ))).trans
          (sw.trans e0)) P0 (fun t => by
        obtain ⟨⟨w, y⟩, z⟩ := t
        refine (hP0 ((w, z), y)).trans ?_
        congr 1
        refine Eq.trans ?_ (reindex_blockDiagonal'_unique
          (fun _ => arthurBlock (I.ρ C.ρ) _ _ ((w, y), z)) (sw.trans e0)).symm
        ext i j
        exact mul_right_comm _ _ _)
    rw [Finset.univ_unique, Finset.singleton_val, Multiset.map_singleton,
      Multiset.singleton_bind, hd1] at h
    exact h
  -- The infinitesimal parameters of `ψ₀'` and `φ_{π₀'}`.
  have hInfNew : JacquetGamma.Infinitesimal I.factors := by
    have h1 := diag_presents hA0
    have h2 := diag_presents hS0
    have h3 := diag_presents hArthur
    have h4 := diag_presents I.coord.shape
    have hkey : (initialStrings c.X.φ₀).bind expandP =
        (initialStrings (MixedGamma.base C) +
          MixedGamma.mixedStrings C.ρ (C.d - 1)).bind expandP + (addedC C).bind expandP := by
      refine Multiset.map_injective initialLabel_injective ?_
      rw [Multiset.map_add, map_bind_expandP, map_bind_expandP, map_bind_expandP,
        Multiset.add_bind]
      simp only [initialStrings_bind_expand]
      rw [add_assoc]
      exact strings_caseC C hC.2.2.1
    rw [hkey] at h1
    rw [extendC_eq, Multiset.add_bind] at h2
    obtain ⟨r', v, hQ⟩ := Presents.exists_blockDiagonal
      (κ := fun l : W × ℤ × ℕ+ => Fin (I.dim l.1) × Fin l.2.2)
      (B := shapeBlock c.X.D.factors.F c.X.D.factors.E I.ρ) ((addedC C).bind expandP)
    have c1 := h1.blockSum h3 hQ
    have c2 := h2.blockSum h4 hQ
    obtain ⟨g0, hg0⟩ := hInf
    have c0 := (JacquetLambda.simConj_of_units g0 hg0).comp
      (Prod.fst : weilSubgroup c.X.D.factors.F c.X.D.factors.E × SL₂ → _)
    obtain ⟨P, hP⟩ := (hcancel _ _ _ (c1.symm.trans (c0.trans c2))).exists_units
    exact ⟨P, fun w => Units.ext (hP (w, 1))⟩
  refine ⟨⟨I.Δ, src, hline src rfl rfl HEq.rfl, p.residual.G.degree, I.ψ, I.φ, hD', ?_,
    hArthur, I.coord.shape, n, A, hdiag, hswap⟩, rfl, rfl, HEq.rfl⟩
  rw [hD']
  exact hInfNew

end Langlands.Endoscopy.CoTempered
