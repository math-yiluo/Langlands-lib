import Langlands.Representation.NormalizedIntertwining.AdjacentSwapRegularity
import Langlands.Representation.NormalizedIntertwining.SegmentRunRangeAssembly
import Langlands.Representation.NormalizedIntertwining.SpehPairHolomorphy
import Langlands.Representation.Classification.CenteredUnitarySegmentParametrization

/-!
# The exchange of two unlinked items

The statement of MW §I.6.3 (ii) (`UnlinkedSpehPairStatement`) for blocks of sizes given up to
an equality of the numbers of members.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section Linked

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "𝕋" => F.canonicalTopologicalData

/-- MW's linkedness of the triples of two Speh blocks at `s`, as in
`UnlinkedSpehPairStatement`. -/
def SpehLinked (Δ Δ' : (𝕋).Segment.{max uF uV, uF})
    (ρ : letI := (𝕋).topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank))
    (ρ' : letI := (𝕋).topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank))
    (k k' : ℕ) (s : Fin 2 → ℂ) : Prop :=
  let y : ℝ := (s 0 - s 1).im
  let t : ℝ := ((Δ.length : ℝ) - 1) / 2
  let t' : ℝ := ((Δ'.length : ℝ) - 1) / 2
  let a : ℝ := (s 0).re - (k : ℝ) / 2
  let b : ℝ := (s 0).re + (k : ℝ) / 2
  let a' : ℝ := (s 1).re - (k' : ℝ) / 2
  let b' : ℝ := (s 1).re + (k' : ℝ) / 2
  (∃ h : Δ'.rank = Δ.rank, letI := (𝕋).topology
    Nonempty (SmoothRep.twist
      ((𝕋).determinantComplexPower Δ.rank (Complex.I * (y : ℂ)))
      ((𝕋).isOpen_ker_determinantComplexPower Δ.rank (Complex.I * (y : ℂ))) ρ.obj ≅
        h ▸ ρ'.obj)) ∧
  (∃ z : ℤ, a - a' - (t - t') = z) ∧
  ((b' + |t - t'| < b ∧ a' + |t - t'| < a ∧ a - b' ≤ 1 + t + t') ∨
    (b + |t - t'| < b' ∧ a + |t - t'| < a' ∧ a' - b ≤ 1 + t + t'))

end Linked

section SegData

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {m : ℕ} (k : Fin m → ℕ) (t₀ : Fin m → ℂ)
  (Δ : Fin m → F.canonicalTopologicalData.Segment.{max uF uV, uF})
  (ρ : letI := F.canonicalTopologicalData.topology;
    ∀ i, SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := (Δ i).rank))

local notation "𝕋" => F.canonicalTopologicalData

/-- Condition (1) of MW §I.6.3 for segments `i`, `j` at the imaginary part of `t₀ i - t₀ j`. -/
def SpehSameLine (i j : Fin m) : Prop :=
  ∃ h : (Δ j).rank = (Δ i).rank, letI := (𝕋).topology
    Nonempty (SmoothRep.twist
      ((𝕋).determinantComplexPower (Δ i).rank (Complex.I * (((t₀ i - t₀ j).im : ℝ) : ℂ)))
      ((𝕋).isOpen_ker_determinantComplexPower (Δ i).rank
        (Complex.I * (((t₀ i - t₀ j).im : ℝ) : ℂ))) (ρ i).obj ≅ h ▸ (ρ j).obj)

/-- The segment data of the members `t₀ i + k i / 2 - j` of square-integrable blocks with
segments `Δ i` and unitary bases `ρ i`. -/
def spehSegmentData : SegmentData m where
  k := k
  top i := (k i : ℝ) / 2 + (t₀ i).re
  t i := (((Δ i).length : ℝ) - 1) / 2
  two_t i := ⟨((Δ i).length : ℤ) - 1, by push_cast; ring⟩
  SameLine i j := SpehSameLine t₀ Δ ρ i j ∨ SpehSameLine t₀ Δ ρ j i
  sameLine_symm _ _ h := h.symm

/-- Linked Speh triples are linked items. -/
theorem spehSegmentData_linked (x y : Fin m × ℕ × ℕ) (hx : x.2.1 ≤ x.2.2) (hy : y.2.1 ≤ y.2.2)
    (s : Fin 2 → ℂ)
    (hs0 : s 0 = t₀ x.1 + ((((k x.1 : ℝ) / 2 - ((x.2.1 + x.2.2 : ℕ) : ℝ) / 2) : ℝ) : ℂ))
    (hs1 : s 1 = t₀ y.1 + ((((k y.1 : ℝ) / 2 - ((y.2.1 + y.2.2 : ℕ) : ℝ) / 2) : ℝ) : ℂ))
    (h : SpehLinked (Δ x.1) (Δ y.1) (ρ x.1) (ρ y.1) (x.2.2 - x.2.1) (y.2.2 - y.2.1) s) :
    (spehSegmentData k t₀ Δ ρ).Linked x y := by
  unfold SpehLinked at h
  simp only at h
  obtain ⟨h1, ⟨z, hz⟩, h3⟩ := h
  have him : (s 0 - s 1).im = (t₀ x.1 - t₀ y.1).im := by
    rw [hs0, hs1]
    simp
  have ha : (s 0).re - ((x.2.2 - x.2.1 : ℕ) : ℝ) / 2 = (spehSegmentData k t₀ Δ ρ).lower x := by
    rw [hs0]
    simp only [SegmentData.lower, spehSegmentData, Complex.add_re, Complex.ofReal_re]
    rw [Nat.cast_sub hx, Nat.cast_add]
    ring
  have hb : (s 0).re + ((x.2.2 - x.2.1 : ℕ) : ℝ) / 2 = (spehSegmentData k t₀ Δ ρ).upper x := by
    rw [hs0]
    simp only [SegmentData.upper, spehSegmentData, Complex.add_re, Complex.ofReal_re]
    rw [Nat.cast_sub hx, Nat.cast_add]
    ring
  have ha' : (s 1).re - ((y.2.2 - y.2.1 : ℕ) : ℝ) / 2 = (spehSegmentData k t₀ Δ ρ).lower y := by
    rw [hs1]
    simp only [SegmentData.lower, spehSegmentData, Complex.add_re, Complex.ofReal_re]
    rw [Nat.cast_sub hy, Nat.cast_add]
    ring
  have hb' : (s 1).re + ((y.2.2 - y.2.1 : ℕ) : ℝ) / 2 = (spehSegmentData k t₀ Δ ρ).upper y := by
    rw [hs1]
    simp only [SegmentData.upper, spehSegmentData, Complex.add_re, Complex.ofReal_re]
    rw [Nat.cast_sub hy, Nat.cast_add]
    ring
  have ht : (((Δ x.1).length : ℝ) - 1) / 2 = (spehSegmentData k t₀ Δ ρ).t x.1 := rfl
  have ht' : (((Δ y.1).length : ℝ) - 1) / 2 = (spehSegmentData k t₀ Δ ρ).t y.1 := rfl
  rw [ha, ha', ht, ht'] at hz
  rw [ha, hb, ha', hb', ht, ht'] at h3
  obtain ⟨hr, he⟩ := h1
  refine ⟨Or.inl ⟨hr, ?_⟩, ⟨z, hz⟩, h3⟩
  have key : ∀ a b : ℝ, a = b →
      (letI := (𝕋).topology;
        Nonempty (SmoothRep.twist ((𝕋).determinantComplexPower (Δ x.1).rank (Complex.I * (a : ℂ)))
          ((𝕋).isOpen_ker_determinantComplexPower (Δ x.1).rank (Complex.I * (a : ℂ)))
          (ρ x.1).obj ≅ hr ▸ (ρ y.1).obj)) →
      (letI := (𝕋).topology;
        Nonempty (SmoothRep.twist ((𝕋).determinantComplexPower (Δ x.1).rank (Complex.I * (b : ℂ)))
          ((𝕋).isOpen_ker_determinantComplexPower (Δ x.1).rank (Complex.I * (b : ℂ)))
          (ρ x.1).obj ≅ hr ▸ (ρ y.1).obj)) := by
    intro a b hab h
    subst hab
    exact h
  exact key _ _ him he

end SegData

section RangeEquiv

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {n : ℕ} (D : BlockShape n) (ρ : Blocks.{uF, uV} T D) (σ : Equiv.Perm (Fin D.length))
  (u : Fin D.length → ℝ) (Q : RationalFamily ρ (permutedBlocks σ ρ) id (permutedParameter σ))

/-- The image of the value is the block image, up to the identification of induced
representations. -/
theorem nonempty_range_equiv_blockImage :
    letI := T.topology
    Nonempty ((Q.value (fun j => (u j : ℂ))).range.toRepresentation.Equiv
      (blockImage T D ρ σ u Q).representation) := by
  let := T.topology
  let A := Q.value (fun j => (u j : ℂ))
  let e := yEquiv T (permutedShape D σ) (permutedBlocks σ ρ) (fun i => u (σ⁻¹ i))
  let e₀ := yEquiv T D ρ u
  have hmem (v : A.range) : e.symm v.1 ∈ (blockLocalValue T D ρ σ u Q).range := by
    obtain ⟨x, hx⟩ := v.2
    refine ⟨e₀.symm x, ?_⟩
    change e.symm (A (e₀ (e₀.symm x))) = e.symm v.1
    rw [Representation.Equiv.apply_symm_apply]
    exact congrArg e.symm hx
  let f : A.range.toRepresentation.IntertwiningMap (blockImage T D ρ σ u Q).representation :=
    { toLinearMap := LinearMap.codRestrict (blockLocalValue T D ρ σ u Q).range.toSubmodule
        (e.symm.toLinearEquiv.toLinearMap.comp A.range.toSubmodule.subtype) hmem
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        exact Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap g v.1 }
  refine ⟨Representation.IntertwiningMap.ofBijective f ⟨fun v w hvw => ?_, fun w => ?_⟩⟩
  · have h := congrArg Subtype.val hvw
    exact Subtype.ext (e.symm.injective h)
  · obtain ⟨z, hz⟩ := w.2
    exact ⟨⟨A (e₀ z), ⟨e₀ z, rfl⟩⟩, Subtype.ext hz⟩

end RangeEquiv

section Transport

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

local notation "𝕋" => F.canonicalTopologicalData

set_option maxHeartbeats 2000000 in
/-- MW §I.6.3 (ii) for two blocks whose numbers of members `L₁ = k + 1`, `L₂ = k' + 1` are given
up to equality: the exchange is holomorphic at `s` and at the exchanged point. -/
theorem unlinkedSpehPair_holomorphic (hUnl : UnlinkedSpehPairStatement.{uF, uV})
    (n n' : ℕ) (hn : 0 < n) (hn' : 0 < n')
    (δ : letI := (𝕋).topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (δ' : letI := (𝕋).topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n' F.Carrier))
    (hδ : letI := (𝕋).topology;
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        (𝕋).IsSquareIntegrable δ.representation)
    (hδ' : letI := (𝕋).topology;
      Representation.IsIrreducible δ'.representation ∧ IsUnitarizable δ'.representation ∧
        (𝕋).IsSquareIntegrable δ'.representation)
    (Δ : (𝕋).Segment.{max uF uV, uF}) (hΔ : Δ.degree = n)
    (ρ : letI := (𝕋).topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank))
    (hρ : (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ)
    (hρu : letI := (𝕋).topology; IsUnitarizable ρ.obj.representation)
    (hhead : (𝕋).IsSegmentHead Δ (hΔ.symm ▸ δ))
    (Δ' : (𝕋).Segment.{max uF uV, uF}) (hΔ' : Δ'.degree = n')
    (ρ' : letI := (𝕋).topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank))
    (hρ' : (Δ'.twist (((Δ'.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ')
    (hρu' : letI := (𝕋).topology; IsUnitarizable ρ'.obj.representation)
    (hhead' : (𝕋).IsSegmentHead Δ' (hΔ'.symm ▸ δ'))
    (k k' L₁ L₂ : ℕ) (hL₁ : L₁ = k + 1) (hL₂ : L₂ = k' + 1)
    (hp₁ : 0 < L₁ * n) (hp₂ : 0 < L₂ * n') (hL₁pos : 0 < L₁) (hL₂pos : 0 < L₂)
    (J : Blocks.{uF, max uF uV} 𝕋 (Shahidi.twoBlocks (L₁ * n) (L₂ * n') hp₁ hp₂))
    (hJ₀ : ∃ A, IsNormalizedValue F ψ ν (B := BlockShape.uniform L₁ n hn)
        Fin.revPerm (fun _ => δ) (fun j => (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      letI := (𝕋).topology; Nonempty (A.range.toRepresentation.Equiv (J 0).representation))
    (hJ₁ : ∃ A, IsNormalizedValue F ψ ν (B := BlockShape.uniform L₂ n' hn')
        Fin.revPerm (fun _ => δ') (fun j => (((k' : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      letI := (𝕋).topology; Nonempty (A.range.toRepresentation.Equiv (J 1).representation))
    (s : Fin 2 → ℂ) (hnl : ¬ SpehLinked Δ Δ' ρ ρ' k k' s) :
    IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1) J s ∧
      IsNormalizedHolomorphicAt F ψ ν
        (B := permutedShape (Shahidi.twoBlocks (L₁ * n) (L₂ * n') hp₁ hp₂) (Equiv.swap 0 1))
        (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2))
        (permutedBlocks (Equiv.swap 0 1) J)
        (permutedParameter (B := Shahidi.twoBlocks (L₁ * n) (L₂ * n') hp₁ hp₂)
          (Equiv.swap 0 1) s) := by
  subst hL₁ hL₂
  exact (hUnl p F ψ ν n n' hn hn' δ δ' hδ hδ' Δ hΔ ρ hρ hρu hhead Δ' hΔ' ρ' hρ' hρu' hhead'
    k k' J hJ₀ hJ₁ s hnl).2

end Transport

end Langlands.NormalizedIntertwining
