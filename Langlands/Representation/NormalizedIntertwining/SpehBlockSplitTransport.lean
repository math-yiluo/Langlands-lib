import Langlands.Representation.NormalizedIntertwining.SpehBlockSplitEmbedding
import Langlands.Representation.NormalizedIntertwining.SpehBlockSplitFine

/-!
# The Speh-block embedding for two blocks

Mœglin–Waldspurger (1989), §I.6.3, printed p. 623: a Speh block `J(δ, a, b)` for `(δ, k)`,
`k = k₁ + k₂ + 1`, embeds into `J(δ, a, a + k₁) × J(δ, a + k₁ + 1, b)`. In the notation of the
Library, a representation `V` with `IsSpehBlock δ (k₁ + k₂ + 1) V` embeds into
`I((ρ₀, ρ₁), (-(k₂ + 1)/2, (k₁ + 1)/2))` on the shape of two blocks of sizes `(k₁ + 1) n` and
`(k₂ + 1) n`, with `IsSpehBlock δ k₁ ρ₀` and `IsSpehBlock δ k₂ ρ₁`. This module transports
`exists_spehSegment_embedding` from the segment picture to these shapes.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Shahidi

universe uF uV

section Congr

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

/-- Being isomorphic to the image of a normalized value is unchanged under heterogeneous
equalities of the rank, the shape, the blocks, the parameter, the permutation and the
representation. -/
theorem exists_normalizedValue_range_congr {N N' : ℕ} (hN : N = N') {B : BlockShape N}
    {B' : BlockShape N'} (hB : HEq B B')
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {π' : Blocks.{uF, max uF uV} F.canonicalTopologicalData B'} (hπ : HEq π π')
    {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ} (hs : HEq s s')
    {σ : Equiv.Perm (Fin B.length)} {σ' : Equiv.Perm (Fin B'.length)} (hσ : HEq σ σ')
    {V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier)}
    {V' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N' F.Carrier)} (hV : HEq V V')
    (h : ∃ A, IsNormalizedValue.{uF, uV} F ψ ν σ π s A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv V.representation)) :
    ∃ A, IsNormalizedValue.{uF, uV} F ψ ν σ' π' s' A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv V'.representation) := by
  subst hN
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hπ
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hσ
  obtain rfl := eq_of_heq hV
  exact h

/-- `exists_normalizedValue_range_congr` with the hypothesis first, so that the source data are
read off from it. -/
theorem exists_normalizedValue_range_of_heq {N N' : ℕ} {B : BlockShape N} {B' : BlockShape N'}
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {π' : Blocks.{uF, max uF uV} F.canonicalTopologicalData B'}
    {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ}
    {σ : Equiv.Perm (Fin B.length)} {σ' : Equiv.Perm (Fin B'.length)}
    {V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier)}
    {V' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N' F.Carrier)}
    (h : ∃ A, IsNormalizedValue.{uF, uV} F ψ ν σ π s A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv V.representation))
    (hN : N = N') (hB : HEq B B') (hπ : HEq π π') (hs : HEq s s') (hσ : HEq σ σ')
    (hV : HEq V V') :
    ∃ A, IsNormalizedValue.{uF, uV} F ψ ν σ' π' s' A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv V'.representation) :=
  exists_normalizedValue_range_congr hN hB hπ hs hσ hV h

/-- An injection into `I(π, s)` is transported along heterogeneous equalities of the rank, the
shape, the blocks, the parameter and the source. -/
theorem exists_injective_induced_congr {N N' : ℕ} (hN : N = N') {B : BlockShape N}
    {B' : BlockShape N'} (hB : HEq B B')
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {π' : Blocks.{uF, max uF uV} F.canonicalTopologicalData B'} (hπ : HEq π π')
    {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ} (hs : HEq s s')
    {V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier)}
    {V' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N' F.Carrier)} (hV : HEq V V')
    (h : ∃ f : (letI := F.canonicalTopologicalData.topology
        V.representation.IntertwiningMap
          (induced F.canonicalTopologicalData B π s).representation),
      Function.Injective f) :
    ∃ f : (letI := F.canonicalTopologicalData.topology
        V'.representation.IntertwiningMap
          (induced F.canonicalTopologicalData B' π' s').representation),
      Function.Injective f := by
  subst hN
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hπ
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hV
  exact h

/-- `exists_injective_induced_congr` with the hypothesis first, so that the source data are read
off from it. -/
theorem exists_injective_induced_of_heq {N N' : ℕ} {B : BlockShape N} {B' : BlockShape N'}
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {π' : Blocks.{uF, max uF uV} F.canonicalTopologicalData B'}
    {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ}
    {V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier)}
    {V' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N' F.Carrier)}
    (h : ∃ f : (letI := F.canonicalTopologicalData.topology
        V.representation.IntertwiningMap
          (induced F.canonicalTopologicalData B π s).representation),
      Function.Injective f)
    (hN : N = N') (hB : HEq B B') (hπ : HEq π π') (hs : HEq s s') (hV : HEq V V') :
    ∃ f : (letI := F.canonicalTopologicalData.topology
        V'.representation.IntertwiningMap
          (induced F.canonicalTopologicalData B' π' s').representation),
      Function.Injective f := by
  subst hN
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hπ
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hV
  exact h

/-- Being a Speh block is unchanged under an equality of the length and a heterogeneous equality
of the representation. -/
theorem isSpehBlock_of_heq (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} {hn : 0 < n}
    {δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)} {k k' : ℕ} (hk : k = k')
    {V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k + 1) * n) F.Carrier)}
    {V' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k' + 1) * n) F.Carrier)}
    (hV : HEq V V') (h : IsSpehBlock F ψ ν hn δ k V) : IsSpehBlock F ψ ν hn δ k' V' := by
  subst hk
  obtain rfl := eq_of_heq hV
  exact h

/-- A smooth representation of `GL_N` has a heterogeneously equal copy for every `N' = N`. -/
theorem exists_heq_smoothRep {N N' : ℕ} (hN : N = N')
    (V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier)) :
    ∃ V' : (letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N' F.Carrier)), HEq V V' := by
  subst hN
  exact ⟨V, HEq.rfl⟩

/-- A block family has a heterogeneously equal copy on every heterogeneously equal shape. -/
theorem exists_heq_blocks {N N' : ℕ} (hN : N = N') {B : BlockShape N} {B' : BlockShape N'}
    (hB : HEq B B') (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B) :
    ∃ π' : Blocks.{uF, max uF uV} F.canonicalTopologicalData B', HEq π π' := by
  subst hN
  obtain rfl := eq_of_heq hB
  exact ⟨π, HEq.rfl⟩

/-- The blocks of heterogeneously equal block families are heterogeneously equal. -/
theorem heq_apply_of_heq_blocks {N N' : ℕ} (hN : N = N') {B : BlockShape N}
    {B' : BlockShape N'} (hB : HEq B B') (hl : B.length = B'.length)
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {π' : Blocks.{uF, max uF uV} F.canonicalTopologicalData B'} (hπ : HEq π π')
    (i : Fin B.length) : HEq (π i) (π' (Fin.cast hl i)) := by
  subst hN
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hπ
  rfl

/-- Functions of the index on `Fin L` and `Fin L'`, `L = L'`, agree heterogeneously. -/
theorem heq_fun_fin {L L' : ℕ} (hL : L = L') (g : ℕ → ℂ) :
    HEq (fun j : Fin L => g j) (fun j : Fin L' => g j) := by
  subst hL
  rfl

/-- The order-reversing permutations of `Fin L` and `Fin L'`, `L = L'`, agree
heterogeneously. -/
theorem heq_revPerm {L L' : ℕ} (hL : L = L') :
    HEq (Fin.revPerm : Equiv.Perm (Fin L)) (Fin.revPerm : Equiv.Perm (Fin L')) := by
  subst hL
  rfl

end Congr

section Embedding

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

local notation "T" => F.canonicalTopologicalData

set_option maxHeartbeats 400000 in
/-- MW §I.6.3, printed p. 623: a representation `V` with `IsSpehBlock δ (k₁ + k₂ + 1) V`,
viewed as a representation `V'` of `GL_{(k₁ + 1) n + (k₂ + 1) n}`, embeds into
`I((ρ₀, ρ₁), (-(k₂ + 1)/2, (k₁ + 1)/2))` with `IsSpehBlock δ k₁ ρ₀` and
`IsSpehBlock δ k₂ ρ₁`, `n = n₀ + 1`. -/
theorem exists_spehBlock_split_embedding (n₀ k₁ k₂ : ℕ)
    (δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n₀ + 1) F.Carrier))
    (hδ : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation)
    (V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k₁ + k₂ + 1 + 1) * (n₀ + 1)) F.Carrier))
    (hV : IsSpehBlock F ψ ν (Nat.succ_pos n₀) δ (k₁ + k₂ + 1) V)
    (V' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ
        (GeneralLinear ((k₁ + 1) * (n₀ + 1) + (k₂ + 1) * (n₀ + 1)) F.Carrier))
    (hVV' : HEq V V') :
    ∃ ρ : Blocks.{uF, max uF uV} T (twoBlocks ((k₁ + 1) * (n₀ + 1)) ((k₂ + 1) * (n₀ + 1))
        (Nat.mul_pos k₁.succ_pos n₀.succ_pos) (Nat.mul_pos k₂.succ_pos n₀.succ_pos)),
      IsSpehBlock F ψ ν (Nat.succ_pos n₀) δ k₁ (ρ 0) ∧
      IsSpehBlock F ψ ν (Nat.succ_pos n₀) δ k₂ (ρ 1) ∧
      ∃ f : (letI := F.canonicalTopologicalData.topology
          V'.representation.IntertwiningMap
            (induced T (twoBlocks ((k₁ + 1) * (n₀ + 1)) ((k₂ + 1) * (n₀ + 1))
              (Nat.mul_pos k₁.succ_pos n₀.succ_pos) (Nat.mul_pos k₂.succ_pos n₀.succ_pos))
              ρ (spehSplitShift k₁ k₂)).representation),
        Function.Injective f := by
  have hN₁ : (k₁ + k₂ + 1 + 1) * (n₀ + 1) =
      ∑ i, (![k₁, k₂] i + 1) * ((fun _ : Fin 2 => n₀) i + 1) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hl : k₁ + k₂ + 1 + 1 = ∑ i, (![k₁, k₂] i + 1) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  obtain ⟨V'', hV''⟩ := exists_heq_smoothRep hN₁ V
  have hB : HEq (BlockShape.uniform (k₁ + k₂ + 1 + 1) (n₀ + 1) (Nat.succ_pos n₀))
      (segmentShape (fun _ : Fin 2 => n₀) ![k₁, k₂]) :=
    blockShape_heq_of_size hN₁ hl fun _ => rfl
  have hπ : HEq (fun _ => δ : Blocks.{uF, max uF uV} T
        (BlockShape.uniform (k₁ + k₂ + 1 + 1) (n₀ + 1) (Nat.succ_pos n₀)))
      (segmentBlocks T (n := fun _ : Fin 2 => n₀) ![k₁, k₂] (fun _ => δ)) :=
    blocks_heq_of_shape_heq T hN₁ hB hl _ _ fun _ => HEq.rfl
  have hs : HEq (fun j : Fin (k₁ + k₂ + 1 + 1) =>
        (((((k₁ + k₂ + 1 : ℕ) : ℝ) / 2 - (j : ℕ) : ℝ)) : ℂ))
      (fun j : Fin (∑ i, (![k₁, k₂] i + 1)) =>
        (((((k₁ + k₂ + 1 : ℕ) : ℝ) / 2 - (j : ℕ) : ℝ)) : ℂ)) :=
    heq_fun_fin hl fun j => (((((k₁ + k₂ + 1 : ℕ) : ℝ) / 2 - (j : ℝ) : ℝ)) : ℂ)
  have hσ : HEq (Fin.revPerm : Equiv.Perm (Fin (k₁ + k₂ + 1 + 1)))
      (segmentReversal ![k₁, k₂] * spehSplitPerm k₁ k₂) := by
    rw [spehSplitPerm, mul_inv_cancel_left]
    exact heq_revPerm hl
  obtain ⟨J, hJ, hf⟩ := exists_spehSegment_embedding ψ ν n₀ k₁ k₂ δ hδ V''
    (exists_normalizedValue_range_of_heq hV hN₁ (by exact hB) (by exact hπ) (by exact hs)
      (by exact hσ) hV'')
  have hN₂ : ∑ i, (![k₁, k₂] i + 1) * ((fun _ : Fin 2 => n₀) i + 1) =
      (k₁ + 1) * (n₀ + 1) + (k₂ + 1) * (n₀ + 1) := Fin.sum_univ_two _
  have hB₂ : HEq (segmentBlockShape (fun _ : Fin 2 => n₀) ![k₁, k₂])
      (twoBlocks ((k₁ + 1) * (n₀ + 1)) ((k₂ + 1) * (n₀ + 1))
        (Nat.mul_pos k₁.succ_pos n₀.succ_pos) (Nat.mul_pos k₂.succ_pos n₀.succ_pos)) :=
    blockShape_heq_of_size hN₂ rfl fun i => by fin_cases i <;> rfl
  obtain ⟨ρ, hρ⟩ := exists_heq_blocks hN₂ hB₂ J
  refine ⟨ρ, isSpehBlock_of_heq F ψ ν rfl (by exact heq_apply_of_heq_blocks hN₂ hB₂ rfl hρ (0 : Fin 2))
      (hJ (0 : Fin 2)),
    isSpehBlock_of_heq F ψ ν rfl (by exact heq_apply_of_heq_blocks hN₂ hB₂ rfl hρ (1 : Fin 2))
      (hJ (1 : Fin 2)), ?_⟩
  have e := exists_injective_induced_of_heq
    (B' := twoBlocks ((k₁ + 1) * (n₀ + 1)) ((k₂ + 1) * (n₀ + 1))
      (Nat.mul_pos k₁.succ_pos n₀.succ_pos) (Nat.mul_pos k₂.succ_pos n₀.succ_pos))
    (π' := ρ) (s' := spehSplitShift k₁ k₂) (V' := V') hf hN₂ hB₂ hρ HEq.rfl (hV''.symm.trans hVV')
  exact e

end Embedding

end Langlands.NormalizedIntertwining
