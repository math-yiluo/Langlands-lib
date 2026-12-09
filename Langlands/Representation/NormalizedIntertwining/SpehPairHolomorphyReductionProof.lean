import Langlands.Representation.NormalizedIntertwining.SpehPairHolomorphyReduction
import Langlands.Group.GL.AdjacentMergeShape

/-!
# Proof of the reduction of Mœglin–Waldspurger §I.6.3 (ii)

Mœglin–Waldspurger (1989), §I.6.3, proof of the Lemma, printed pp. 622–624. The theorem
`unlinkedSpehPairReduction` proves `UnlinkedSpehPairReductionStatement`: MW §I.4 (i), MW
§I.6.3 (i), the rank-one step of the proof of §I.6.3 and the implication "⇐" of MW §I.5 (ii)
imply MW §I.6.3 (ii). See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

section Transport

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

/-- Holomorphy of the normalized operator is transported along an equality of total ranks
and heterogeneous equalities of the shapes, permutations, blocks and points. -/
theorem isNormalizedHolomorphicAt_of_heq {N₁ N₂ : ℕ} (hN : N₁ = N₂)
    {S₁ : BlockShape N₁} {S₂ : BlockShape N₂} (hS : HEq S₁ S₂)
    {σ₁ : Equiv.Perm (Fin S₁.length)} {σ₂ : Equiv.Perm (Fin S₂.length)} (hσ : HEq σ₁ σ₂)
    {π₁ : Blocks.{uF, max uF uV} F.canonicalTopologicalData S₁}
    {π₂ : Blocks.{uF, max uF uV} F.canonicalTopologicalData S₂} (hπ : HEq π₁ π₂)
    {s₁ : Fin S₁.length → ℂ} {s₂ : Fin S₂.length → ℂ} (hs : HEq s₁ s₂)
    (h : IsNormalizedHolomorphicAt F ψ ν σ₁ π₁ s₁) :
    IsNormalizedHolomorphicAt F ψ ν σ₂ π₂ s₂ := by
  subst hN
  cases hS
  cases hσ
  cases hπ
  cases hs
  exact h

end Transport

/-- Two block shapes of possibly different total ranks are heterogeneously equal when the
ranks, the lengths and the sizes agree. -/
theorem blockShape_heq_of_size {N₁ N₂ : ℕ} (hN : N₁ = N₂) {S₁ : BlockShape N₁}
    {S₂ : BlockShape N₂} (hl : S₁.length = S₂.length)
    (hs : ∀ i, S₁.size i = S₂.size (Fin.cast hl i)) : HEq S₁ S₂ := by
  subst hN
  exact heq_of_eq (BlockShape.ext_of_size hl hs)

/-- The swapped two-block shape `(m', m)` is the permutation of `(m, m')` by the
transposition, up to the commutativity of the total rank. -/
theorem twoBlocks_heq_permutedShape {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') :
    HEq (Shahidi.twoBlocks m' m hm' hm)
      (permutedShape (Shahidi.twoBlocks m m' hm hm') (Equiv.swap 0 1)) := by
  refine blockShape_heq_of_size (Nat.add_comm m' m) rfl ?_
  intro i
  fin_cases i <;> simp [permutedShape, BlockShape.permute, Shahidi.twoBlocks]

/-- MW's condition (1) is symmetric: if `ρ' ⊗ |det|^{-iy} ≅ ρ`, then `ρ ⊗ |det|^{iy} ≅ ρ'`. -/
theorem twist_iso_symm {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {d d' : ℕ}
    (A : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d F.Carrier))
    (A' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d' F.Carrier))
    (y y' : ℝ) (hy : y' = -y)
    (h : ∃ h : d = d', letI := F.canonicalTopologicalData.topology
      Nonempty (SmoothRep.twist
        (F.canonicalTopologicalData.determinantComplexPower d' (Complex.I * (y' : ℂ)))
        (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower d'
          (Complex.I * (y' : ℂ))) A' ≅ h ▸ A)) :
    ∃ h : d' = d, letI := F.canonicalTopologicalData.topology
      Nonempty (SmoothRep.twist
        (F.canonicalTopologicalData.determinantComplexPower d (Complex.I * (y : ℂ)))
        (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower d
          (Complex.I * (y : ℂ))) A ≅ h ▸ A') := by
  let _ := F.canonicalTopologicalData.topology
  obtain ⟨h, ⟨e⟩⟩ := h
  subst h
  subst hy
  refine ⟨rfl, ⟨?_⟩⟩
  have hχ : IsOpen ((F.canonicalTopologicalData.determinantComplexPower d
      (Complex.I * (y : ℂ))).ker : Set (GeneralLinear d F.Carrier)) :=
    F.canonicalTopologicalData.isOpen_ker_determinantComplexPower d (Complex.I * (y : ℂ))
  have hχ' : IsOpen ((F.canonicalTopologicalData.determinantComplexPower d
      (Complex.I * ((-y : ℝ) : ℂ))).ker : Set (GeneralLinear d F.Carrier)) :=
    F.canonicalTopologicalData.isOpen_ker_determinantComplexPower d (Complex.I * ((-y : ℝ) : ℂ))
  have hprod : F.canonicalTopologicalData.determinantComplexPower d (Complex.I * (y : ℂ)) *
      F.canonicalTopologicalData.determinantComplexPower d (Complex.I * ((-y : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((-y : ℝ) : ℂ) = -(Complex.I * (y : ℂ)) by push_cast; ring,
      F.canonicalTopologicalData.determinantComplexPower_neg]
    exact mul_inv_cancel
      (F.canonicalTopologicalData.determinantComplexPower d (Complex.I * (y : ℂ)))
  have h1 : IsOpen ((1 : GeneralLinear d F.Carrier →* ℂˣ).ker :
      Set (GeneralLinear d F.Carrier)) := by
    rw [MonoidHom.ker_one, Subgroup.coe_top]
    exact isOpen_univ
  have hχχ' : IsOpen ((F.canonicalTopologicalData.determinantComplexPower d
      (Complex.I * (y : ℂ)) * F.canonicalTopologicalData.determinantComplexPower d
        (Complex.I * ((-y : ℝ) : ℂ))).ker : Set (GeneralLinear d F.Carrier)) := by
    rw [hprod]
    exact h1
  have hcongr : ∀ (η η' : GeneralLinear d F.Carrier →* ℂˣ) (hη : η = η')
      (h₁ : IsOpen (η.ker : Set (GeneralLinear d F.Carrier)))
      (h₂ : IsOpen (η'.ker : Set (GeneralLinear d F.Carrier)))
      (B : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d F.Carrier)),
      B.twist η h₁ = B.twist η' h₂ := by
    intro η η' hη h₁ h₂ B
    subst hη
    rfl
  exact SmoothRep.twistIso _ hχ e.symm ≪≫ SmoothRep.twistTwistIso _ _ hχ hχ' hχχ' _ ≪≫
    CategoryTheory.eqToIso (hcongr _ _ hprod hχχ' h1 _) ≪≫ SmoothRep.twistOneIso h1 _

/-- Condition (1) depends on the imaginary part only through its value. -/
theorem exists_twist_iso_of_eq {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {d d' : ℕ}
    (A : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d F.Carrier))
    (A' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d' F.Carrier))
    {u u' : ℝ} (hu : u = u')
    (h : ∃ h : d' = d, letI := F.canonicalTopologicalData.topology
      Nonempty (SmoothRep.twist
        (F.canonicalTopologicalData.determinantComplexPower d (Complex.I * (u : ℂ)))
        (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower d
          (Complex.I * (u : ℂ))) A ≅ h ▸ A')) :
    ∃ h : d' = d, letI := F.canonicalTopologicalData.topology
      Nonempty (SmoothRep.twist
        (F.canonicalTopologicalData.determinantComplexPower d (Complex.I * (u' : ℂ)))
        (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower d
          (Complex.I * (u' : ℂ))) A ≅ h ▸ A') := by
  subst hu
  exact h

set_option maxHeartbeats 1000000 in
/-- The holomorphy part of MW's proof of §I.6.3 (ii). With the data of
`UnlinkedSpehPairStatement`, if conditions (1), (2) and (3)(ii) do not all hold, then
`N(σ, J, ·)` is holomorphic at `s`. -/
theorem spehPair_holomorphicAt_of_not_linked_right
    (hDP : DiscretePairPoleStatement.{uF, uV})
    (hDom : SpehPairDominationHolomorphyStatement.{uF, uV})
    (hN1 : SpehPairRankOneHolomorphyStatement.{uF, uV})
    (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (n n' : ℕ) (hn : 0 < n) (hn' : 0 < n')
    (δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (δ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n' F.Carrier))
    (hδ : letI := F.canonicalTopologicalData.topology;
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation)
    (hδ' : letI := F.canonicalTopologicalData.topology;
      Representation.IsIrreducible δ'.representation ∧ IsUnitarizable δ'.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ'.representation)
    (Δ : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ : Δ.degree = n)
    (ρ : letI := F.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank))
    (hρ : (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ)
    (hρu : letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ.obj.representation)
    (hhead : F.canonicalTopologicalData.IsSegmentHead Δ (hΔ.symm ▸ δ))
    (Δ' : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ' : Δ'.degree = n')
    (ρ' : letI := F.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank))
    (hρ' : (Δ'.twist (((Δ'.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ')
    (hρu' : letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ'.obj.representation)
    (hhead' : F.canonicalTopologicalData.IsSegmentHead Δ' (hΔ'.symm ▸ δ'))
    (k k' : ℕ)
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData
      (Shahidi.twoBlocks ((k + 1) * n) ((k' + 1) * n')
        (Nat.mul_pos k.succ_pos hn) (Nat.mul_pos k'.succ_pos hn')))
    (hJ0 : ∃ A, IsNormalizedValue F ψ ν (B := BlockShape.uniform (k + 1) n hn)
        Fin.revPerm (fun _ => δ) (fun j => (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv (J 0).representation))
    (hJ1 : ∃ A, IsNormalizedValue F ψ ν (B := BlockShape.uniform (k' + 1) n' hn')
        Fin.revPerm (fun _ => δ') (fun j => (((k' : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv (J 1).representation))
    (s : Fin 2 → ℂ)
    (hnot :
      let y : ℝ := (s 0 - s 1).im
      let t : ℝ := ((Δ.length : ℝ) - 1) / 2
      let t' : ℝ := ((Δ'.length : ℝ) - 1) / 2
      let a : ℝ := (s 0).re - (k : ℝ) / 2
      let b : ℝ := (s 0).re + (k : ℝ) / 2
      let a' : ℝ := (s 1).re - (k' : ℝ) / 2
      let b' : ℝ := (s 1).re + (k' : ℝ) / 2
      ¬ ((∃ h : Δ'.rank = Δ.rank, letI := F.canonicalTopologicalData.topology
          Nonempty (SmoothRep.twist
            (F.canonicalTopologicalData.determinantComplexPower Δ.rank (Complex.I * (y : ℂ)))
            (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower Δ.rank
              (Complex.I * (y : ℂ))) ρ.obj ≅ h ▸ ρ'.obj)) ∧
        (∃ z : ℤ, a - a' - (t - t') = z) ∧
        (b + |t - t'| < b' ∧ a + |t - t'| < a' ∧ a' - b ≤ 1 + t + t'))) :
    IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1) J s := by
  dsimp only at hnot
  by_cases hd : (s 1).re + (k' : ℝ) / 2 - |((Δ.length : ℝ) - 1) / 2 - ((Δ'.length : ℝ) - 1) / 2|
        ≤ (s 0).re + (k : ℝ) / 2 ∨
      (s 1).re - (k' : ℝ) / 2 - |((Δ.length : ℝ) - 1) / 2 - ((Δ'.length : ℝ) - 1) / 2|
        ≤ (s 0).re - (k : ℝ) / 2
  · exact hDom p F ψ ν n n' hn hn' δ δ' hδ hδ' Δ hΔ ρ hρ hρu hhead Δ' hΔ' ρ' hρ' hρu' hhead'
      k k' J hJ0 hJ1 s hd
  simp only [not_or, not_le] at hd
  obtain ⟨hb, ha⟩ := hd
  let π : Blocks.{uF, max uF uV} F.canonicalTopologicalData (Shahidi.twoBlocks n n' hn hn') :=
    Fin.cases δ (Fin.cases δ' finZeroElim)
  have hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ IsUnitarizable (π i).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (π i).representation := by
    intro i
    fin_cases i
    · exact hδ
    · exact hδ'
  refine hN1 p F ψ ν n n' hn hn' δ δ' hδ hδ' k k' J hJ0 hJ1 π rfl rfl s ?_
  intro j j'
  refine (hDP p F ψ ν n n' hn hn' π hπ Δ hΔ ρ hρ hρu hhead Δ' hΔ' ρ' hρ' hρu' hhead' _).1 ?_
  rintro ⟨h1, ⟨z, hz⟩, hlo, -⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hz hlo
  have hre : (s 0 + (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ) -
      (s 1 + (((k' : ℝ) / 2 - (j' : ℕ) : ℝ) : ℂ))).re =
        (s 0).re - (s 1).re + ((k : ℝ) / 2 - (j : ℕ)) - ((k' : ℝ) / 2 - (j' : ℕ)) := by
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    ring
  rw [hre] at hz hlo
  have h1' := exists_twist_iso_of_eq ρ.obj ρ'.obj (u' := (s 0 - s 1).im) ?_ h1
  swap
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sub_im, Complex.add_im,
      Complex.ofReal_im]
    ring
  have hj : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hj' : ((j' : ℕ) : ℝ) ≤ (k' : ℝ) := by
    exact_mod_cast Nat.lt_succ_iff.mp j'.isLt
  apply hnot
  refine ⟨h1', ⟨z + (Δ'.length : ℤ) - 1 - k + (j : ℕ) + k' - (j' : ℕ), ?_⟩, ?_, ?_, ?_⟩
  · push_cast
    linarith
  · linarith
  · linarith
  · linarith

set_option maxHeartbeats 1000000 in
/-- MW §I.6.3 (ii) follows from MW §I.4 (i), MW §I.6.3 (i), the rank-one step of the proof
of §I.6.3 and the implication "⇐" of MW §I.5 (ii). -/
theorem unlinkedSpehPairReduction : UnlinkedSpehPairReductionStatement.{uF, uV} := by
  intro hDP hDom hN1 hN2 p hp F ψ ν n n' hn hn' δ δ' hδ hδ' Δ hΔ ρ hρ hρu hhead
    Δ' hΔ' ρ' hρ' hρu' hhead' k k' J hJ0 hJ1 s S σ y t t' a b a' b' linked hlinked
  have hhol : IsNormalizedHolomorphicAt F ψ ν σ J s :=
    spehPair_holomorphicAt_of_not_linked_right hDP hDom hN1 p F ψ ν n n' hn hn' δ δ' hδ hδ'
      Δ hΔ ρ hρ hρu hhead Δ' hΔ' ρ' hρ' hρu' hhead' k k' J hJ0 hJ1 s
      (fun ⟨h1, h2, h3⟩ => hlinked ⟨h1, h2, Or.inr h3⟩)
  have hhol' : IsNormalizedHolomorphicAt F ψ ν (B := permutedShape S σ) σ
      (permutedBlocks σ J) (permutedParameter σ s) := by
    let Jsw : Blocks.{uF, max uF uV} F.canonicalTopologicalData
        (Shahidi.twoBlocks ((k' + 1) * n') ((k + 1) * n)
          (Nat.mul_pos k'.succ_pos hn') (Nat.mul_pos k.succ_pos hn)) :=
      Fin.cases (J 1) (Fin.cases (J 0) finZeroElim)
    let ssw : Fin 2 → ℂ := ![s 1, s 0]
    have H := spehPair_holomorphicAt_of_not_linked_right hDP hDom hN1 p F ψ ν n' n hn' hn
      δ' δ hδ' hδ Δ' hΔ' ρ' hρ' hρu' hhead' Δ hΔ ρ hρ hρu hhead k' k Jsw hJ1 hJ0 ssw ?_
    · refine isNormalizedHolomorphicAt_of_heq (Nat.add_comm _ _)
        (twoBlocks_heq_permutedShape _ _) HEq.rfl ?_ ?_ H
      · apply Function.hfunext rfl
        intro i j hij
        cases hij
        fin_cases i <;> rfl
      · apply heq_of_eq
        funext i
        fin_cases i <;> rfl
    · dsimp only
      rintro ⟨h1, ⟨z, hz⟩, hb, ha, hab⟩
      apply hlinked
      have hy : (ssw 0 - ssw 1).im = -(s 0 - s 1).im := by
        simp only [ssw, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.sub_im]
        ring
      refine ⟨twist_iso_symm ρ.obj ρ'.obj _ _ hy h1, ⟨-z, ?_⟩, Or.inl ⟨?_, ?_, ?_⟩⟩
      · simp only [ssw, Matrix.cons_val_zero, Matrix.cons_val_one] at hz
        simp only [a, a', t, t']
        push_cast
        linarith
      · simp only [ssw, Matrix.cons_val_zero, Matrix.cons_val_one] at hb
        rw [abs_sub_comm] at hb
        simp only [b, b', t, t']
        linarith
      · simp only [ssw, Matrix.cons_val_zero, Matrix.cons_val_one] at ha
        rw [abs_sub_comm] at ha
        simp only [a, a', t, t']
        linarith
      · simp only [ssw, Matrix.cons_val_zero, Matrix.cons_val_one] at hab
        simp only [a, b', t, t']
        linarith
  exact ⟨hN2 p F ψ ν n n' hn hn' δ δ' hδ hδ' k k' J hJ0 hJ1 s hhol hhol', hhol, hhol'⟩

end Langlands.NormalizedIntertwining
