import Langlands.Covering.KazhdanPatterson.CoveredLeviIndividualBlock
import Langlands.Covering.KazhdanPatterson.KPDeterminantPowerLiftComparison
import Langlands.Representation.CuspidalSupport.LeviSplitContraction
import Langlands.Representation.Classification.SegmentHeadJacquetStatement
import Langlands.Group.GL.AdjacentMergeShape

/-!
# The inclusion of a merged pair of blocks

Let `B = (r, …, r)` be the uniform shape of `GL_{tr}` and `C` the shape obtained by merging blocks
`k` and `k + 1`. The merged block of `C` has size `r + r`, with the two-block shape `(r, r)`. This
module shows that including a block of `(r, r)` into the merged block and then the merged block into
the covered Levi of `C` agrees with the direct inclusion of block `k` (resp. `k + 1`) of `B`, on the
preimage of the matrices with `n`-th power determinant. The matrix identity behind it holds for
any nested pair of block inclusions with matching coordinates.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

section Matrix

variable {F : Type*} [Field F] {n : ℕ}

private theorem one_apply_index (B : BlockShape n) (i : Fin B.length) (x y : Fin (B.size i)) :
    (1 : Matrix (Fin n) (Fin n) F) (B.index i x) (B.index i y) =
      (1 : Matrix (Fin (B.size i)) (Fin (B.size i)) F) x y := by
  simp only [Matrix.one_apply, (B.index i).injective.eq_iff]

/-- The entries of a single block inclusion inside its block. -/
theorem leviEmbedding_leviBlockInclusion_apply_index (B : BlockShape n) (i : Fin B.length)
    (M : GeneralLinear (B.size i) F) (x y : Fin (B.size i)) :
    B.leviEmbedding F (leviBlockInclusion B i M) (B.index i x) (B.index i y) = M x y := by
  rw [BlockShape.leviEmbedding_apply_same]
  simp only [leviBlockInclusion, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]

/-- Outside its block in the row, a single block inclusion has the entries of the identity. -/
theorem leviEmbedding_leviBlockInclusion_apply_of_left (B : BlockShape n) (i : Fin B.length)
    (M : GeneralLinear (B.size i) F) (p q : Fin n) (hp : ∀ x, B.index i x ≠ p) :
    B.leviEmbedding F (leviBlockInclusion B i M) p q = (1 : Matrix (Fin n) (Fin n) F) p q := by
  obtain ⟨⟨i₁, x₁⟩, rfl⟩ := B.indexEquiv.surjective p
  obtain ⟨⟨i₂, x₂⟩, rfl⟩ := B.indexEquiv.surjective q
  have hi₁ : i₁ ≠ i := by
    rintro rfl
    exact hp x₁ rfl
  change B.leviEmbedding F _ (B.index i₁ x₁) (B.index i₂ x₂) =
    (1 : Matrix (Fin n) (Fin n) F) (B.index i₁ x₁) (B.index i₂ x₂)
  by_cases h12 : i₁ = i₂
  · subst h12
    rw [BlockShape.leviEmbedding_apply_same, one_apply_index]
    simp only [leviBlockInclusion, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hi₁,
      Units.val_one]
  · rw [B.leviEmbedding_apply_ne F _ x₁ x₂ h12, Matrix.one_apply_ne]
    intro h
    exact h12 (congrArg Sigma.fst (B.indexEquiv.injective h))

/-- Outside its block in the column, a single block inclusion has the entries of the identity. -/
theorem leviEmbedding_leviBlockInclusion_apply_of_right (B : BlockShape n) (i : Fin B.length)
    (M : GeneralLinear (B.size i) F) (p q : Fin n) (hq : ∀ y, B.index i y ≠ q) :
    B.leviEmbedding F (leviBlockInclusion B i M) p q = (1 : Matrix (Fin n) (Fin n) F) p q := by
  obtain ⟨⟨i₁, x₁⟩, rfl⟩ := B.indexEquiv.surjective p
  obtain ⟨⟨i₂, x₂⟩, rfl⟩ := B.indexEquiv.surjective q
  have hi₂ : i₂ ≠ i := by
    rintro rfl
    exact hq x₂ rfl
  change B.leviEmbedding F _ (B.index i₁ x₁) (B.index i₂ x₂) =
    (1 : Matrix (Fin n) (Fin n) F) (B.index i₁ x₁) (B.index i₂ x₂)
  by_cases h12 : i₁ = i₂
  · subst h12
    rw [BlockShape.leviEmbedding_apply_same, one_apply_index]
    simp only [leviBlockInclusion, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hi₂,
      Units.val_one]
  · rw [B.leviEmbedding_apply_ne F _ x₁ x₂ h12, Matrix.one_apply_ne]
    intro h
    exact h12 (congrArg Sigma.fst (B.indexEquiv.injective h))

/-- A block `l` of a shape `P` of block `j` of `C`, included first into block `j` and then into
`GL_n`, gives the same matrices as block `a` of `B`, when the coordinates of the two blocks
agree. -/
theorem leviEmbedding_nested_leviBlockInclusion (B C : BlockShape n) (j : Fin C.length)
    (P : BlockShape (C.size j)) (l : Fin P.length) (a : Fin B.length) (h : P.size l = B.size a)
    (hcoord : ∀ x, C.index j (P.index l x) = B.index a (Fin.cast h x))
    (M₁ : GeneralLinear (P.size l) F) (M₂ : GeneralLinear (B.size a) F)
    (hM : ∀ x y, M₂ (Fin.cast h x) (Fin.cast h y) = M₁ x y) :
    C.leviEmbedding F (leviBlockInclusion C j (P.leviEmbedding F (leviBlockInclusion P l M₁))) =
      B.leviEmbedding F (leviBlockInclusion B a M₂) := by
  have hsurj : ∀ x' : Fin (B.size a), ∃ x, Fin.cast h x = x' :=
    fun x' => ⟨Fin.cast h.symm x', Fin.ext rfl⟩
  apply Units.ext
  ext p q
  by_cases hp : ∃ x', B.index a x' = p
  · obtain ⟨x', rfl⟩ := hp
    obtain ⟨x, rfl⟩ := hsurj x'
    by_cases hq : ∃ y', B.index a y' = q
    · obtain ⟨y', rfl⟩ := hq
      obtain ⟨y, rfl⟩ := hsurj y'
      rw [leviEmbedding_leviBlockInclusion_apply_index B a M₂, hM, ← hcoord x, ← hcoord y,
        leviEmbedding_leviBlockInclusion_apply_index C j,
        leviEmbedding_leviBlockInclusion_apply_index P l]
    · push Not at hq
      rw [leviEmbedding_leviBlockInclusion_apply_of_right B a M₂ _ _ hq, ← hcoord x]
      by_cases hqC : ∃ q', C.index j q' = q
      · obtain ⟨q', rfl⟩ := hqC
        have hq' : ∀ y, P.index l y ≠ q' := by
          intro y hy
          apply hq (Fin.cast h y)
          rw [← hcoord y, hy]
        rw [leviEmbedding_leviBlockInclusion_apply_index C j, one_apply_index,
          leviEmbedding_leviBlockInclusion_apply_of_right P l M₁ _ _ hq']
      · push Not at hqC
        exact leviEmbedding_leviBlockInclusion_apply_of_right C j _ _ _ hqC
  · push Not at hp
    rw [leviEmbedding_leviBlockInclusion_apply_of_left B a M₂ _ _ hp]
    by_cases hpC : ∃ p', C.index j p' = p
    · obtain ⟨p', rfl⟩ := hpC
      have hp' : ∀ x, P.index l x ≠ p' := by
        intro x hx
        apply hp (Fin.cast h x)
        rw [← hcoord x, hx]
      by_cases hqC : ∃ q', C.index j q' = q
      · obtain ⟨q', rfl⟩ := hqC
        rw [leviEmbedding_leviBlockInclusion_apply_index C j, one_apply_index,
          leviEmbedding_leviBlockInclusion_apply_of_left P l M₁ _ _ hp']
      · push Not at hqC
        exact leviEmbedding_leviBlockInclusion_apply_of_right C j _ _ _ hqC
    · push Not at hpC
      exact leviEmbedding_leviBlockInclusion_apply_of_left C j _ _ _ hpC

end Matrix

section Coordinates

variable {t r : ℕ} (hr : 0 < r)

private theorem sum_adjacentMerge_size_eq {k : ℕ} (hk : k + 1 < (BlockShape.uniform t r hr).length)
    (j : Fin ((BlockShape.uniform t r hr).adjacentMerge k hk).length) (hj : j.val = k) :
    ∑ m : Fin j, ((BlockShape.uniform t r hr).adjacentMerge k hk).size (Fin.castLE j.2.le m) =
      k * r := by
  have h : ∀ m : Fin j, ((BlockShape.uniform t r hr).adjacentMerge k hk).size
      (Fin.castLE j.2.le m) = r := by
    intro m
    rw [BlockShape.adjacentMerge_size_of_lt _ k hk _ (by simp only [Fin.val_castLE]; omega)]
    rfl
  rw [Finset.sum_congr rfl fun m _ => h m, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, hj]

theorem ofPair_size_eq {s : ℕ} (hs : r + r = s) (l : Fin (BlockShape.ofPair r r hr hr hs).length) :
    (BlockShape.ofPair r r hr hr hs).size l = r := by
  match l with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨k + 2, hk⟩ => exact absurd hk (by change ¬ (k + 2 < 2); omega)

theorem ofPair_size_eq_uniform {s : ℕ} (hs : r + r = s)
    (l : Fin (BlockShape.ofPair r r hr hr hs).length) (i : Fin (BlockShape.uniform t r hr).length) :
    (BlockShape.ofPair r r hr hr hs).size l = (BlockShape.uniform t r hr).size i :=
  ofPair_size_eq hr hs l

theorem adjacentMerge_pair_lt {k : ℕ} (hk : k + 1 < (BlockShape.uniform t r hr).length) {s : ℕ}
    (hs : r + r = s) (l : Fin (BlockShape.ofPair r r hr hr hs).length) :
    k + l.val < (BlockShape.uniform t r hr).length := by
  have hl := l.isLt
  simp only [BlockShape.ofPair_length] at hl
  omega

/-- In the merge of blocks `k` and `k + 1` of the uniform shape, block `l` of the shape `(r, r)`
of the merged block has the coordinates of block `k + l`. -/
theorem adjacentMerge_index_ofPair {k : ℕ} (hk : k + 1 < (BlockShape.uniform t r hr).length)
    (C : BlockShape (t * r)) (hC : (BlockShape.uniform t r hr).adjacentMerge k hk = C)
    (j : Fin C.length) (hj : j.val = k) (hs : r + r = C.size j)
    (l : Fin (BlockShape.ofPair r r hr hr hs).length)
    (x : Fin ((BlockShape.ofPair r r hr hr hs).size l)) :
    C.index j ((BlockShape.ofPair r r hr hr hs).index l x) =
      (BlockShape.uniform t r hr).index ⟨k + l.val, adjacentMerge_pair_lt hr hk hs l⟩
        (Fin.cast (ofPair_size_eq_uniform hr hs l _) x) := by
  subst hC
  apply Fin.ext
  rw [CuspidalSupport.LeviAdmissibility.index_val, CuspidalSupport.LeviAdmissibility.index_val,
    CuspidalSupport.LeviAdmissibility.index_val, sum_adjacentMerge_size_eq hr hk j hj]
  have h1 : ∑ m : Fin l, (BlockShape.ofPair r r hr hr hs).size (Fin.castLE l.2.le m) = l * r := by
    rw [Finset.sum_congr rfl fun m _ => ofPair_size_eq hr hs _, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h2 : ∑ m : Fin (k + l.val), (BlockShape.uniform t r hr).size
      (Fin.castLE (adjacentMerge_pair_lt hr hk hs l).le m) = (k + l.val) * r := by
    show ∑ _m : Fin (k + l.val), r = (k + l.val) * r
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [h1]
  change k * r + (l.val * r + x.val) =
    ∑ m : Fin (k + l.val), (BlockShape.uniform t r hr).size
      (Fin.castLE (adjacentMerge_pair_lt hr hk hs l).le m) + x.val
  rw [h2]
  ring

end Coordinates

section Cover

private theorem coveredLeviBlockInclusion_inl' {r : ℕ} {F A : Type*} [Field F] [CommGroup A]
    (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) A)
    (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
    (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
      (MonoidHom.id A) (B.leviEmbedding F)) (i : Fin B.length) (a : A) :
    (coveredLeviBlockInclusion B σ κ H c m i (inl (twistedBlockCocycle B κ H c i) a) :
      σ.Extension) = inl σ a := by
  change m.toMonoidHom (twistedBlockInclusion B κ H c i (inl _ a)) = _
  have h : twistedBlockInclusion B κ H c i (inl _ a) = inl (blockLeviCocycle B κ H c) a := by
    apply NormalizedTwoCocycle.Extension.ext
    · rfl
    · exact map_one (leviBlockInclusion B i)
  rw [h]
  exact m.toMonoidHom_inl a

variable {F : Type*} [Field F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

variable {t r k : ℕ} (hr : 0 < r) (hk : k + 1 < (BlockShape.uniform t r hr).length)
  (C : BlockShape (t * r)) (hC : (BlockShape.uniform t r hr).adjacentMerge k hk = C)
  (j : Fin C.length) (hj : j.val = k) (hs : r + r = C.size j)

include hn hA hC hj in
/-- Including the first block of `(r, r)` into the merged block and then into the covered Levi of
the merged shape agrees with including block `k` of the uniform shape, on the preimage of the
matrices with `n`-th power determinant. -/
theorem coveredLeviBlockInclusion_ofPair_zero
    (mp : NormalizedTwoCocycle.MapData (blockLeviCocycle C (fun i => K (C.size i)) H c)
      (G (t * r)) (MonoidHom.id _) (C.leviEmbedding F))
    (m₂ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair r r hr hr hs)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c) (G (C.size j))
      (MonoidHom.id _) ((BlockShape.ofPair r r hr hr hs).leviEmbedding F))
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.uniform t r hr)
        (fun i => K ((BlockShape.uniform t r hr).size i)) H c) (G (t * r))
      (MonoidHom.id _) ((BlockShape.uniform t r hr).leviEmbedding F))
    (x : (G r).Extension)
    (hx : x ∈ determinantPowerPreimage (G r) n) :
    ((coveredLeviBlockInclusion C (G (t * r)) (fun i => K (C.size i)) H c mp j
        (coveredLeviBlockInclusion (BlockShape.ofPair r r hr hr hs) (G (C.size j))
          (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ (0 : Fin 2) x :
            (G (C.size j)).Extension)) : (G (t * r)).Extension) =
      coveredLeviBlockInclusion (BlockShape.uniform t r hr) (G (t * r))
        (fun i => K ((BlockShape.uniform t r hr).size i)) H c m ⟨k, Nat.lt_of_succ_lt hk⟩ x := by
  let P := BlockShape.ofPair r r hr hr hs
  let f : (G r).Extension →* (G (t * r)).Extension :=
    ((leviPreimage C (G (t * r))).subtype.comp
      (coveredLeviBlockInclusion C (G (t * r)) (fun i => K (C.size i)) H c mp j)).comp
      ((leviPreimage P (G (C.size j))).subtype.comp
        (coveredLeviBlockInclusion P (G (C.size j)) (fun i => K (P.size i)) H c m₂ (0 : Fin 2)))
  let g : (G r).Extension →* (G (t * r)).Extension :=
    (leviPreimage (BlockShape.uniform t r hr) (G (t * r))).subtype.comp
      (coveredLeviBlockInclusion (BlockShape.uniform t r hr) (G (t * r))
        (fun i => K ((BlockShape.uniform t r hr).size i)) H c m ⟨k, Nat.lt_of_succ_lt hk⟩)
  refine coverHom_eq_on_determinantPowerPreimage hr hn hA (G r) (G (t * r)) f g
    (fun y => ?_) (fun a => ?_) hx
  · change C.leviEmbedding F (leviBlockInclusion C j
        (P.leviEmbedding F (leviBlockInclusion P (0 : Fin 2) (projection (G r) y)))) =
      (BlockShape.uniform t r hr).leviEmbedding F
        (leviBlockInclusion (BlockShape.uniform t r hr) ⟨k, Nat.lt_of_succ_lt hk⟩
          (projection (G r) y))
    exact leviEmbedding_nested_leviBlockInclusion (BlockShape.uniform t r hr) C j P (0 : Fin 2)
      ⟨k, Nat.lt_of_succ_lt hk⟩ (ofPair_size_eq_uniform hr hs _ _)
      (fun z => adjacentMerge_index_ofPair hr hk C hC j hj hs _ z) _ _ (fun _ _ => rfl)
  · have h1 := coveredLeviBlockInclusion_inl' P (G (C.size j)) (fun i => K (P.size i)) H c m₂
      (0 : Fin 2) a
    have h2 := coveredLeviBlockInclusion_inl' C (G (t * r)) (fun i => K (C.size i)) H c mp j a
    have h3 := coveredLeviBlockInclusion_inl' (BlockShape.uniform t r hr) (G (t * r))
      (fun i => K ((BlockShape.uniform t r hr).size i)) H c m ⟨k, Nat.lt_of_succ_lt hk⟩ a
    exact (congrArg (fun z => ((coveredLeviBlockInclusion C (G (t * r)) (fun i => K (C.size i))
      H c mp j z : leviPreimage C (G (t * r))) : (G (t * r)).Extension)) h1).trans
        (h2.trans h3.symm)

include hn hA hC hj in
/-- Including the second block of `(r, r)` into the merged block and then into the covered Levi
of the merged shape agrees with including block `k + 1` of the uniform shape, on the preimage of
the matrices with `n`-th power determinant. -/
theorem coveredLeviBlockInclusion_ofPair_one
    (mp : NormalizedTwoCocycle.MapData (blockLeviCocycle C (fun i => K (C.size i)) H c)
      (G (t * r)) (MonoidHom.id _) (C.leviEmbedding F))
    (m₂ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair r r hr hr hs)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c) (G (C.size j))
      (MonoidHom.id _) ((BlockShape.ofPair r r hr hr hs).leviEmbedding F))
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.uniform t r hr)
        (fun i => K ((BlockShape.uniform t r hr).size i)) H c) (G (t * r))
      (MonoidHom.id _) ((BlockShape.uniform t r hr).leviEmbedding F))
    (x : (G r).Extension)
    (hx : x ∈ determinantPowerPreimage (G r) n) :
    ((coveredLeviBlockInclusion C (G (t * r)) (fun i => K (C.size i)) H c mp j
        (coveredLeviBlockInclusion (BlockShape.ofPair r r hr hr hs) (G (C.size j))
          (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ (1 : Fin 2) x :
            (G (C.size j)).Extension)) : (G (t * r)).Extension) =
      coveredLeviBlockInclusion (BlockShape.uniform t r hr) (G (t * r))
        (fun i => K ((BlockShape.uniform t r hr).size i)) H c m ⟨k + 1, hk⟩ x := by
  let P := BlockShape.ofPair r r hr hr hs
  let f : (G r).Extension →* (G (t * r)).Extension :=
    ((leviPreimage C (G (t * r))).subtype.comp
      (coveredLeviBlockInclusion C (G (t * r)) (fun i => K (C.size i)) H c mp j)).comp
      ((leviPreimage P (G (C.size j))).subtype.comp
        (coveredLeviBlockInclusion P (G (C.size j)) (fun i => K (P.size i)) H c m₂ (1 : Fin 2)))
  let g : (G r).Extension →* (G (t * r)).Extension :=
    (leviPreimage (BlockShape.uniform t r hr) (G (t * r))).subtype.comp
      (coveredLeviBlockInclusion (BlockShape.uniform t r hr) (G (t * r))
        (fun i => K ((BlockShape.uniform t r hr).size i)) H c m ⟨k + 1, hk⟩)
  refine coverHom_eq_on_determinantPowerPreimage hr hn hA (G r) (G (t * r)) f g
    (fun y => ?_) (fun a => ?_) hx
  · change C.leviEmbedding F (leviBlockInclusion C j
        (P.leviEmbedding F (leviBlockInclusion P (1 : Fin 2) (projection (G r) y)))) =
      (BlockShape.uniform t r hr).leviEmbedding F
        (leviBlockInclusion (BlockShape.uniform t r hr) ⟨k + 1, hk⟩ (projection (G r) y))
    exact leviEmbedding_nested_leviBlockInclusion (BlockShape.uniform t r hr) C j P (1 : Fin 2)
      ⟨k + 1, hk⟩ (ofPair_size_eq_uniform hr hs _ _)
      (fun z => adjacentMerge_index_ofPair hr hk C hC j hj hs _ z) _ _ (fun _ _ => rfl)
  · have h1 := coveredLeviBlockInclusion_inl' P (G (C.size j)) (fun i => K (P.size i)) H c m₂
      (1 : Fin 2) a
    have h2 := coveredLeviBlockInclusion_inl' C (G (t * r)) (fun i => K (C.size i)) H c mp j a
    have h3 := coveredLeviBlockInclusion_inl' (BlockShape.uniform t r hr) (G (t * r))
      (fun i => K ((BlockShape.uniform t r hr).size i)) H c m ⟨k + 1, hk⟩ a
    exact (congrArg (fun z => ((coveredLeviBlockInclusion C (G (t * r)) (fun i => K (C.size i))
      H c mp j z : leviPreimage C (G (t * r))) : (G (t * r)).Extension)) h1).trans
        (h2.trans h3.symm)

end Cover

end Langlands.KazhdanPatterson
