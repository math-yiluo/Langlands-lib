import Langlands.Representation.NormalizedIntertwining.SegmentRunSpeh
import Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImage

/-!
# The item-level exchange operator

The images of the item reversals are irreducible (Langlands quotient images), and the exchange
of two adjacent unlinked items of an arrangement has a presentation regular at the centres
with surjective value.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section Items

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {m : ℕ} (n : Fin m → ℕ)
  (π : letI := F.canonicalTopologicalData.topology;
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
  (Qi : ∀ x : Fin m × ℕ × ℕ, RationalFamily (itemBlocks F.canonicalTopologicalData n π x)
    (permutedBlocks Fin.revPerm (itemBlocks F.canonicalTopologicalData n π x)) id
    (permutedParameter Fin.revPerm))

local notation "𝕋" => F.canonicalTopologicalData

/-- The image of the reversal of an item is irreducible and admissible. -/
theorem itemImage_irreducible (hL : LanglandsQuotientImageStatement.{uF, uV})
    (hπ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation ∧ (𝕋).IsSquareIntegrable (π i).representation)
    (hQi : ∀ x, IsNormalizedPresentation F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x) (Qi x))
    (hQv : ∀ x, (Qi x).IsRegularAt (fun j => (itemSourceOffsets n x j : ℂ)))
    (x : Fin m × ℕ × ℕ) :
    letI := (𝕋).topology
    Representation.IsIrreducible (blockImage 𝕋 (itemShape n x) (itemBlocks 𝕋 n π x) Fin.revPerm
      (itemSourceOffsets n x) (Qi x)).representation ∧
    (blockImage 𝕋 (itemShape n x) (itemBlocks 𝕋 n π x) Fin.revPerm
      (itemSourceOffsets n x) (Qi x)).IsAdmissible := by
  let := (𝕋).topology
  have hanti : Antitone (fun j : Fin (itemShape n x).length =>
      ((itemSourceOffsets n x j : ℂ)).re) := by
    intro i j hij
    simp only [Complex.ofReal_re, itemSourceOffsets]
    have : ((i : ℕ) : ℝ) ≤ (j : ℕ) := by exact_mod_cast hij
    linarith
  obtain ⟨-, hhead⟩ := hL p F ψ ν _ (itemShape n x) (itemBlocks 𝕋 n π x) (fun _ => hπ x.1) _ hanti
  have h := hhead _ ⟨Qi x, hQi x, hQv x, rfl⟩
  obtain ⟨e⟩ := nonempty_range_equiv_blockImage 𝕋 (itemShape n x) (itemBlocks 𝕋 n π x)
    Fin.revPerm (itemSourceOffsets n x) (Qi x)
  have hirr := (isIrreducible_iff_of_equiv e).mp h.1
  exact ⟨hirr, Classification.TwoFactorCommutativity.isAdmissible_of_isIrreducible F 𝕋 _
    (blockImage 𝕋 (itemShape n x) (itemBlocks 𝕋 n π x) Fin.revPerm
      (itemSourceOffsets n x) (Qi x)).isSmooth hirr⟩

theorem itemImage_heq {x z : Fin m × ℕ × ℕ} (h : x = z) :
    HEq (blockImage 𝕋 (itemShape n x) (itemBlocks 𝕋 n π x) Fin.revPerm (itemSourceOffsets n x) (Qi x))
      (blockImage 𝕋 (itemShape n z) (itemBlocks 𝕋 n π z) Fin.revPerm (itemSourceOffsets n z)
        (Qi z)) := by
  subst h
  rfl

/-- The two item images as blocks of a two-block shape. -/
def itemPairBlocks (x y : Fin m × ℕ × ℕ) (hn₁ : 0 < itemLen x * (n x.1 + 1))
    (hn₂ : 0 < itemLen y * (n y.1 + 1)) :
    Blocks.{uF, max uF uV} 𝕋 (Shahidi.twoBlocks _ _ hn₁ hn₂) := fun c =>
  Fin.cases (blockImage 𝕋 (itemShape n x) (itemBlocks 𝕋 n π x) Fin.revPerm
      (itemSourceOffsets n x) (Qi x))
    (fun c' => Fin.cases (blockImage 𝕋 (itemShape n y) (itemBlocks 𝕋 n π y) Fin.revPerm
      (itemSourceOffsets n y) (Qi y)) (fun z => z.elim0) c') c

set_option maxHeartbeats 1000000 in
theorem itemImage_value (hQi : ∀ x, IsNormalizedPresentation F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x) (Qi x))
    (hQv : ∀ x, (Qi x).IsRegularAt (fun j => (itemSourceOffsets n x j : ℂ)))
    (x : Fin m × ℕ × ℕ) :
    ∃ A, IsNormalizedValue F ψ ν (B := BlockShape.uniform (itemLen x) (n x.1 + 1) (Nat.succ_pos _))
        Fin.revPerm (fun _ => π x.1)
        (fun j => ((((x.2.2 - x.2.1 : ℕ) : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      letI := (𝕋).topology; Nonempty (A.range.toRepresentation.Equiv
        (blockImage 𝕋 (itemShape n x) (itemBlocks 𝕋 n π x) Fin.revPerm
          (itemSourceOffsets n x) (Qi x)).representation) :=
  ⟨_, ⟨Qi x, hQi x, hQv x, rfl⟩, nonempty_range_equiv_blockImage 𝕋 (itemShape n x)
      (itemBlocks 𝕋 n π x) Fin.revPerm (itemSourceOffsets n x) (Qi x)⟩

set_option maxHeartbeats 400000 in
theorem itemPair_value₀ (hQi : ∀ x, IsNormalizedPresentation F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x) (Qi x))
    (hQv : ∀ x, (Qi x).IsRegularAt (fun j => (itemSourceOffsets n x j : ℂ)))
    (x y : Fin m × ℕ × ℕ)
    (hn₁ : 0 < itemLen x * (n x.1 + 1)) (hn₂ : 0 < itemLen y * (n y.1 + 1)) :
    ∃ A, IsNormalizedValue F ψ ν (B := BlockShape.uniform (itemLen x) (n x.1 + 1) (Nat.succ_pos _))
        Fin.revPerm (fun _ => π x.1)
        (fun j => ((((x.2.2 - x.2.1 : ℕ) : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      letI := (𝕋).topology; Nonempty (A.range.toRepresentation.Equiv
        (itemPairBlocks n π Qi x y hn₁ hn₂ 0).representation) :=
  itemImage_value ψ ν n π Qi hQi hQv x

set_option maxHeartbeats 400000 in
theorem itemPair_value₁ (hQi : ∀ x, IsNormalizedPresentation F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x) (Qi x))
    (hQv : ∀ x, (Qi x).IsRegularAt (fun j => (itemSourceOffsets n x j : ℂ)))
    (x y : Fin m × ℕ × ℕ)
    (hn₁ : 0 < itemLen x * (n x.1 + 1)) (hn₂ : 0 < itemLen y * (n y.1 + 1)) :
    ∃ A, IsNormalizedValue F ψ ν (B := BlockShape.uniform (itemLen y) (n y.1 + 1) (Nat.succ_pos _))
        Fin.revPerm (fun _ => π y.1)
        (fun j => ((((y.2.2 - y.2.1 : ℕ) : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      letI := (𝕋).topology; Nonempty (A.range.toRepresentation.Equiv
        (itemPairBlocks n π Qi x y hn₁ hn₂ 1).representation) :=
  itemImage_value ψ ν n π Qi hQi hQv y

set_option maxHeartbeats 1000000 in
/-- MW §I.6.3 (ii) for two unlinked items. -/
theorem itemPair_holomorphic (hUnl : UnlinkedSpehPairStatement.{uF, uV})
    (hπ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation ∧ (𝕋).IsSquareIntegrable (π i).representation)
    (hQi : ∀ x, IsNormalizedPresentation F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x) (Qi x))
    (hQv : ∀ x, (Qi x).IsRegularAt (fun j => (itemSourceOffsets n x j : ℂ)))
    (k : Fin m → ℕ) (t₀ : Fin m → ℂ)
    (Δ : Fin m → (𝕋).Segment.{max uF uV, uF}) (hΔ : ∀ i, (Δ i).degree = n i + 1)
    (ρ : letI := (𝕋).topology;
      ∀ i, SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := (Δ i).rank))
    (hρ : ∀ i, ((Δ i).twist ((((Δ i).length : ℝ) - 1) / 2)).base.IsRepresentedBy (ρ i))
    (hρu : ∀ i, letI := (𝕋).topology; IsUnitarizable (ρ i).obj.representation)
    (hhead : ∀ i, (𝕋).IsSegmentHead (Δ i) ((hΔ i).symm ▸ π i))
    (x y : Fin m × ℕ × ℕ) (hvx : x.2.1 ≤ x.2.2) (hvy : y.2.1 ≤ y.2.2)
    (hn₁ : 0 < itemLen x * (n x.1 + 1)) (hn₂ : 0 < itemLen y * (n y.1 + 1))
    (s₂ : Fin 2 → ℂ)
    (hs0 : s₂ 0 = t₀ x.1 + ((((k x.1 : ℝ) / 2 - ((x.2.1 + x.2.2 : ℕ) : ℝ) / 2) : ℝ) : ℂ))
    (hs1 : s₂ 1 = t₀ y.1 + ((((k y.1 : ℝ) / 2 - ((y.2.1 + y.2.2 : ℕ) : ℝ) / 2) : ℝ) : ℂ))
    (hnl : ¬ (spehSegmentData k t₀ Δ ρ).Linked x y) :
    IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1) (itemPairBlocks n π Qi x y hn₁ hn₂) s₂ ∧
      IsNormalizedHolomorphicAt F ψ ν
        (B := permutedShape (Shahidi.twoBlocks _ _ hn₁ hn₂) (Equiv.swap 0 1))
        (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2))
        (permutedBlocks (Equiv.swap 0 1) (itemPairBlocks n π Qi x y hn₁ hn₂))
        (permutedParameter (B := Shahidi.twoBlocks _ _ hn₁ hn₂) (Equiv.swap 0 1) s₂) := by
  have hposx : 0 < itemLen x := by unfold itemLen; omega
  have hposy : 0 < itemLen y := by unfold itemLen; omega
  exact unlinkedSpehPair_holomorphic ψ ν hUnl (n x.1 + 1) (n y.1 + 1) (Nat.succ_pos _)
    (Nat.succ_pos _) (π x.1) (π y.1) ⟨(hπ x.1).1, (hπ x.1).2.2.1, (hπ x.1).2.2.2⟩
    ⟨(hπ y.1).1, (hπ y.1).2.2.1, (hπ y.1).2.2.2⟩
    (Δ x.1) (hΔ x.1) (ρ x.1) (hρ x.1) (hρu x.1) (hhead x.1)
    (Δ y.1) (hΔ y.1) (ρ y.1) (hρ y.1) (hρu y.1) (hhead y.1)
    (x.2.2 - x.2.1) (y.2.2 - y.2.1) (itemLen x) (itemLen y)
    (by unfold itemLen; omega) (by unfold itemLen; omega) hn₁ hn₂ hposx hposy
    (itemPairBlocks.{uF, uV} n π Qi x y hn₁ hn₂)
    (itemPair_value₀ ψ ν n π Qi hQi hQv x y hn₁ hn₂)
    (itemPair_value₁ ψ ν n π Qi hQi hQv x y hn₁ hn₂)
    s₂ (fun hl => hnl (spehSegmentData_linked k t₀ Δ ρ x y hvx hvy s₂ hs0 hs1 hl))

section ItemIndex

variable (k : Fin m → ℕ) {A : List (Fin m × ℕ × ℕ)} (hA : IsArrangement k A)

theorem arrShape_size_item (g : Fin (arrShape n hA).length) {x : Fin m × ℕ × ℕ} (hg : A[g] = x) :
    (arrShape n hA).size g = itemLen x * (n x.1 + 1) := by
  change itemLen A[g] * (n (A[g]).1 + 1) = _
  rw [hg]

theorem localImage_item_heq (g : Fin (arrShape n hA).length) {x : Fin m × ℕ × ℕ} (hg : A[g] = x) :
    HEq (blockImage 𝕋 (itemShape n x) (itemBlocks 𝕋 n π x) Fin.revPerm (itemSourceOffsets n x)
        (Qi x))
      (localImage 𝕋 (arrShape n hA) (arrRefinement n hA) (arrBlocks 𝕋 n k π hA)
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g]) g) :=
  itemImage_heq n π Qi hg.symm

theorem arrCentre_item (t₀ : Fin m → ℂ) (g : Fin A.length) {x : Fin m × ℕ × ℕ} (hg : A[g] = x) :
    arrCentre k t₀ g = t₀ x.1 + ((((k x.1 : ℝ) / 2 - ((x.2.1 + x.2.2 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
  unfold arrCentre
  rw [hg]

theorem localImage_irreducible (hL : LanglandsQuotientImageStatement.{uF, uV})
    (hπ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation ∧ (𝕋).IsSquareIntegrable (π i).representation)
    (hQi : ∀ x, IsNormalizedPresentation F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x) (Qi x))
    (hQv : ∀ x, (Qi x).IsRegularAt (fun j => (itemSourceOffsets n x j : ℂ)))
    (g : Fin (arrShape n hA).length) :
    letI := (𝕋).topology
    Representation.IsIrreducible (localImage 𝕋 (arrShape n hA) (arrRefinement n hA)
        (arrBlocks 𝕋 n k π hA) (fun _ => Fin.revPerm) (arrSourceOffsets n k hA)
        (fun g => Qi A[g]) g).representation ∧
      (localImage 𝕋 (arrShape n hA) (arrRefinement n hA) (arrBlocks 𝕋 n k π hA)
        (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g]) g).IsAdmissible :=
  itemImage_irreducible ψ ν n π Qi hL hπ hQi hQv A[g]

end ItemIndex

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- The exchange of the adjacent unlinked items at positions `j`, `j + 1` of an arrangement: a
presentation of the exchange of the item images, regular at the centres, with surjective
value. -/
theorem exists_itemSwapQ (hcoc : NormalizedCocycleStatement.{uF, uV})
    (hUnl : UnlinkedSpehPairStatement.{uF, uV}) (hL : LanglandsQuotientImageStatement.{uF, uV})
    (hπ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation ∧ (𝕋).IsSquareIntegrable (π i).representation)
    (hQi : ∀ x, IsNormalizedPresentation F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x) (Qi x))
    (hQv : ∀ x, (Qi x).IsRegularAt (fun j => (itemSourceOffsets n x j : ℂ)))
    (k : Fin m → ℕ) (t₀ : Fin m → ℂ)
    (Δ : Fin m → (𝕋).Segment.{max uF uV, uF}) (hΔ : ∀ i, (Δ i).degree = n i + 1)
    (ρ : letI := (𝕋).topology;
      ∀ i, SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := (Δ i).rank))
    (hρ : ∀ i, ((Δ i).twist ((((Δ i).length : ℝ) - 1) / 2)).base.IsRepresentedBy (ρ i))
    (hρu : ∀ i, letI := (𝕋).topology; IsUnitarizable (ρ i).obj.representation)
    (hhead : ∀ i, (𝕋).IsSegmentHead (Δ i) ((hΔ i).symm ▸ π i))
    {A : List (Fin m × ℕ × ℕ)} (hA : IsArrangement k A) (j : ℕ) (hlen : j + 1 < A.length)
    (x y : Fin m × ℕ × ℕ)
    (hgx : A[(⟨j, Nat.lt_of_succ_lt hlen⟩ : Fin A.length)] = x) (hgy : A[(⟨j + 1, hlen⟩ : Fin A.length)] = y)
    (hnl : ¬ (spehSegmentData k t₀ Δ ρ).Linked x y) :
    ∃ Q : RationalFamily (localImage 𝕋 (arrShape n hA) (arrRefinement n hA)
        (arrBlocks 𝕋 n k π hA) (fun _ => Fin.revPerm) (arrSourceOffsets n k hA)
        (fun g => Qi A[g]))
      (permutedBlocks (B := arrShape n hA)
        (Equiv.swap (⟨j, Nat.lt_of_succ_lt hlen⟩ : Fin (arrShape n hA).length) ⟨j + 1, hlen⟩)
        (localImage 𝕋 (arrShape n hA) (arrRefinement n hA) (arrBlocks 𝕋 n k π hA)
          (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g])))
      id (permutedParameter (B := arrShape n hA)
        (Equiv.swap (⟨j, Nat.lt_of_succ_lt hlen⟩ : Fin (arrShape n hA).length) ⟨j + 1, hlen⟩)),
      IsNormalizedPresentation F ψ ν (B := arrShape n hA)
        (Equiv.swap (⟨j, Nat.lt_of_succ_lt hlen⟩ : Fin (arrShape n hA).length) ⟨j + 1, hlen⟩)
        (localImage 𝕋 (arrShape n hA) (arrRefinement n hA) (arrBlocks 𝕋 n k π hA)
          (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g])) Q ∧
      Q.IsRegularAt (arrCentre k t₀) ∧ Function.Surjective (Q.value (arrCentre k t₀)) := by
  have hmx : x ∈ A := by
    rw [← hgx]
    exact List.getElem_mem _
  have hmy : y ∈ A := by
    rw [← hgy]
    exact List.getElem_mem _
  have hvx := ((isArrangement_iff _).mp hA).1 x hmx
  have hvy := ((isArrangement_iff _).mp hA).1 y hmy
  have hn₁ : 0 < itemLen x * (n x.1 + 1) :=
    Nat.mul_pos (by unfold itemLen; omega) (Nat.succ_pos _)
  have hn₂ : 0 < itemLen y * (n y.1 + 1) :=
    Nat.mul_pos (by unfold itemLen; omega) (Nat.succ_pos _)
  have hpair := itemPair_holomorphic.{uF, uV} ψ ν n π Qi hUnl hπ hQi hQv k t₀ Δ hΔ ρ hρ hρu hhead x y
    hvx.1 hvy.1 hn₁ hn₂ ![arrCentre k t₀ ⟨j, Nat.lt_of_succ_lt hlen⟩, arrCentre k t₀ ⟨j + 1, hlen⟩]
    (arrCentre_item k t₀ _ hgx) (arrCentre_item k t₀ _ hgy) hnl
  have hres := exists_adjacentSwap_surjective_of_lt.{uF, uV} ψ ν (arrShape n hA) j hlen hcoc
    (localImage 𝕋 (arrShape n hA) (arrRefinement n hA) (arrBlocks 𝕋 n k π hA)
      (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi A[g]))
    (localImage_irreducible.{uF, uV} ψ ν n π Qi k hA hL hπ hQi hQv) (arrCentre k t₀)
    (Nat.lt_of_succ_lt hlen) hn₁ hn₂
    (arrShape_size_item n k hA _ hgx) (arrShape_size_item n k hA _ hgy)
    (itemPairBlocks.{uF, uV} n π Qi x y hn₁ hn₂)
    (localImage_item_heq.{uF, uV} n π Qi k hA _ hgx) (localImage_item_heq.{uF, uV} n π Qi k hA _ hgy)
    ![arrCentre k t₀ ⟨j, Nat.lt_of_succ_lt hlen⟩, arrCentre k t₀ ⟨j + 1, hlen⟩] rfl rfl
    hpair.1 hpair.2
  obtain ⟨Q, hQ, hreg, hsurj⟩ := hres
  refine ⟨Q, ?_, hreg, hsurj⟩
  exact hQ

omit [Fact p.Prime] in
theorem swapPerm_eq (L R : List (Fin m × ℕ × ℕ)) (x y : Fin m × ℕ × ℕ)
    (hlen : L.length + 1 < (L ++ x :: y :: R).length) :
    swapPerm L R x y =
      Equiv.swap (⟨L.length, Nat.lt_of_succ_lt hlen⟩ : Fin (L ++ x :: y :: R).length)
        ⟨L.length + 1, hlen⟩ :=
  rfl

/-- Presentations transport along equal permutations. -/
theorem exists_presentation_of_perm_eq {N : ℕ} {D : BlockShape N} (J : Blocks.{uF, max uF uV} 𝕋 D)
    (s : Fin D.length → ℂ) {σ σ' : Equiv.Perm (Fin D.length)} (h : σ = σ') :
    (∃ Q : RationalFamily J (permutedBlocks σ J) id (permutedParameter σ),
      IsNormalizedPresentation F ψ ν σ J Q ∧ Q.IsRegularAt s ∧ Function.Surjective (Q.value s)) →
    ∃ Q : RationalFamily J (permutedBlocks σ' J) id (permutedParameter σ'),
      IsNormalizedPresentation F ψ ν σ' J Q ∧ Q.IsRegularAt s ∧ Function.Surjective (Q.value s) := by
  subst h
  exact id

set_option maxHeartbeats 1500000 in
/-- The exchange of two adjacent unlinked items of different segments: a presentation of the
exchange of the item images, regular at the centres, with surjective value. -/
theorem exists_swapQ (hcoc : NormalizedCocycleStatement.{uF, uV})
    (hUnl : UnlinkedSpehPairStatement.{uF, uV}) (hL : LanglandsQuotientImageStatement.{uF, uV})
    (hπ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation ∧ (𝕋).IsSquareIntegrable (π i).representation)
    (hQi : ∀ x, IsNormalizedPresentation F ψ ν Fin.revPerm (itemBlocks 𝕋 n π x) (Qi x))
    (hQv : ∀ x, (Qi x).IsRegularAt (fun j => (itemSourceOffsets n x j : ℂ)))
    (k : Fin m → ℕ) (t₀ : Fin m → ℂ)
    (Δ : Fin m → (𝕋).Segment.{max uF uV, uF}) (hΔ : ∀ i, (Δ i).degree = n i + 1)
    (ρ : letI := (𝕋).topology;
      ∀ i, SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := (Δ i).rank))
    (hρ : ∀ i, ((Δ i).twist ((((Δ i).length : ℝ) - 1) / 2)).base.IsRepresentedBy (ρ i))
    (hρu : ∀ i, letI := (𝕋).topology; IsUnitarizable (ρ i).obj.representation)
    (hhead : ∀ i, (𝕋).IsSegmentHead (Δ i) ((hΔ i).symm ▸ π i))
    (L R : List (Fin m × ℕ × ℕ)) (x y : Fin m × ℕ × ℕ)
    (hA : IsArrangement k (L ++ x :: y :: R))
    (hnl : ¬ (spehSegmentData k t₀ Δ ρ).Linked x y) :
    ∃ Q : RationalFamily (localImage 𝕋 (arrShape n hA) (arrRefinement n hA)
        (arrBlocks 𝕋 n k π hA) (fun _ => Fin.revPerm) (arrSourceOffsets n k hA)
        (fun g => Qi (L ++ x :: y :: R)[g]))
      (permutedBlocks (B := arrShape n hA) (swapPerm L R x y)
        (localImage 𝕋 (arrShape n hA) (arrRefinement n hA) (arrBlocks 𝕋 n k π hA)
          (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi (L ++ x :: y :: R)[g])))
      id (permutedParameter (B := arrShape n hA) (swapPerm L R x y)),
      IsNormalizedPresentation F ψ ν (B := arrShape n hA) (swapPerm L R x y)
        (localImage 𝕋 (arrShape n hA) (arrRefinement n hA) (arrBlocks 𝕋 n k π hA)
          (fun _ => Fin.revPerm) (arrSourceOffsets n k hA) (fun g => Qi (L ++ x :: y :: R)[g])) Q ∧
      Q.IsRegularAt (arrCentre k t₀) ∧ Function.Surjective (Q.value (arrCentre k t₀)) := by
  have hlen : L.length + 1 < (L ++ x :: y :: R).length := by simp
  have hres := exists_itemSwapQ.{uF, uV} ψ ν n π Qi hcoc hUnl hL hπ hQi hQv k t₀ Δ hΔ ρ hρ hρu hhead hA
      L.length hlen x y (by simp) (by simp) hnl
  have h2 := exists_presentation_of_perm_eq.{uF, uV} ψ ν _ _ (swapPerm_eq L R x y hlen).symm hres
  exact h2

end Items

end Langlands.NormalizedIntertwining
