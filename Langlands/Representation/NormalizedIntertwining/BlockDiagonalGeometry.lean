import Langlands.Representation.NormalizedIntertwining.BlockDiagonalStages
import Langlands.Representation.NormalizedIntertwining.SegmentReversalGeometry

/-!
# Coordinates for block-diagonal permutations

A block-diagonal permutation of a flattened block list keeps the outer blocks fixed. Its
inversions, and the coordinates of its intertwining integral, are the disjoint union of those
of the permutations of the inner blocks.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis

variable {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (σ : ∀ g, Equiv.Perm (Fin (S g).length))

local notation "e" => B.flattenBlockEquiv S
local notation "τ" => blockDiagonalPermutation B S σ

/-- A pair of flattened blocks is inverted exactly when both lie in one outer block and form an
inversion of its inner permutation. -/
theorem mem_blockDiagonal_inversions_iff (i j : Fin B.length) (a : Fin (S i).length)
    (b : Fin (S j).length) :
    (e ⟨i, a⟩, e ⟨j, b⟩) ∈ permutationInversions (B.flatten S).length τ ↔
      ∃ h : i = j, a.val < b.val ∧ σ j b < σ j (h ▸ a) := by
  rw [mem_permutationInversions_iff]
  change (_ < _ ∧ τ (e ⟨j, b⟩) < τ (e ⟨i, a⟩)) ↔ _
  rw [blockDiagonalPermutation_apply, blockDiagonalPermutation_apply,
    B.flattenBlockEquiv_lt_iff, B.flattenBlockEquiv_lt_iff]
  constructor
  · rintro ⟨hab, hba⟩
    rcases hab with hij | ⟨hij, hab⟩
    · rcases hba with hji | ⟨hji, _⟩
      · exact (lt_asymm hij hji).elim
      · exact (ne_of_lt hij hji.symm).elim
    · simp only at hij
      subst hij
      refine ⟨rfl, hab, ?_⟩
      rcases hba with hji | ⟨-, hba⟩
      · exact (lt_irrefl _ hji).elim
      · exact hba
  · rintro ⟨rfl, hab, hba⟩
    exact ⟨Or.inr ⟨rfl, hab⟩, Or.inr ⟨rfl, hba⟩⟩

/-- The inversions of the block-diagonal permutation are the disjoint union of those of the
inner permutations. -/
theorem prod_blockDiagonal_inversions {M : Type*} [CommMonoid M]
    (f : Fin (B.flatten S).length × Fin (B.flatten S).length → M) :
    ∏ q ∈ permutationInversions _ τ, f q =
      ∏ i, ∏ ab ∈ permutationInversions _ (σ i), f (e ⟨i, ab.1⟩, e ⟨i, ab.2⟩) := by
  classical
  let embed (q : Σ i : Fin B.length, Fin (S i).length × Fin (S i).length) :=
    (e ⟨q.1, q.2.1⟩, e ⟨q.1, q.2.2⟩)
  symm
  refine (Finset.prod_sigma Finset.univ
    (fun i : Fin B.length => permutationInversions _ (σ i)) (f ∘ embed)).symm.trans ?_
  refine Finset.prod_bij (fun q _ => embed q) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i, a, b⟩ h
    have h' := (mem_permutationInversions_iff _ _ _).mp (Finset.mem_sigma.mp h).2
    exact (mem_blockDiagonal_inversions_iff B S σ i i a b).mpr ⟨rfl, h'.1, h'.2⟩
  · rintro ⟨i, a, b⟩ _ ⟨j, c, d⟩ _ h
    have h₁ := (e).injective (congrArg Prod.fst h)
    have h₂ := (e).injective (congrArg Prod.snd h)
    have h₀ : i = j := congrArg Sigma.fst h₁
    subst j
    have hac : a = c := eq_of_heq (Sigma.mk.inj_iff.mp h₁).2
    have hbd : b = d := eq_of_heq (Sigma.mk.inj_iff.mp h₂).2
    subst c
    subst d
    rfl
  · rintro ⟨u, v⟩ huv
    obtain ⟨⟨i, a⟩, rfl⟩ := (e).surjective u
    obtain ⟨⟨j, b⟩, rfl⟩ := (e).surjective v
    obtain ⟨rfl, hab, hba⟩ := (mem_blockDiagonal_inversions_iff B S σ i j a b).mp huv
    refine ⟨⟨i, a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact (mem_permutationInversions_iff _ _ _).mpr ⟨hab, hba⟩

theorem blockDiagonal_inv :
    (blockDiagonalPermutation B S σ)⁻¹ = blockDiagonalPermutation B S (fun g => (σ g)⁻¹) := by
  apply Equiv.ext
  intro k
  obtain ⟨⟨i, a⟩, rfl⟩ := (e).surjective k
  rw [blockDiagonalPermutation_symm_apply, blockDiagonalPermutation_apply]

section InversionCoordinates

private theorem blockDiagonal_invertedPair_iff (i j : Fin B.length) (a : Fin (S i).length)
    (b : Fin (S j).length) :
    (e ⟨i, a⟩ < e ⟨j, b⟩ ∧ τ⁻¹ (e ⟨j, b⟩) < τ⁻¹ (e ⟨i, a⟩)) ↔
      ∃ h : i = j, a.val < b.val ∧ (σ j)⁻¹ b < (σ j)⁻¹ (h ▸ a) := by
  rw [blockDiagonal_inv]
  exact (mem_permutationInversions_iff _ (blockDiagonalPermutation B S fun g => (σ g)⁻¹)
    (e ⟨i, a⟩, e ⟨j, b⟩)).symm.trans
      (mem_blockDiagonal_inversions_iff B S (fun g => (σ g)⁻¹) i j a b)

private def blockDiagonalInvertedPairMap (i : Fin B.length) (q : InvertedPair (S i) (σ i)) :
    InvertedPair (B.flatten S) τ :=
  let a := q.val.val.1
  let b := q.val.val.2
  let h := (blockDiagonal_invertedPair_iff B S σ i i a b).mpr ⟨rfl, q.val.property, q.property⟩
  ⟨⟨(e ⟨i, a⟩, e ⟨i, b⟩), h.1⟩, h.2⟩

private def blockDiagonalInvertedPairEquiv :
    (Σ i, InvertedPair (S i) (σ i)) ≃ InvertedPair (B.flatten S) τ := by
  refine Equiv.ofBijective (fun q => blockDiagonalInvertedPairMap B S σ q.1 q.2) ⟨?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    have h₁ := (e).injective (congrArg (fun q : InvertedPair (B.flatten S) τ =>
      q.val.val.1) h)
    have h₂ := (e).injective (congrArg (fun q : InvertedPair (B.flatten S) τ =>
      q.val.val.2) h)
    change (⟨i, a.val.val.1⟩ : Σ l, Fin (S l).length) = ⟨j, b.val.val.1⟩ at h₁
    change (⟨i, a.val.val.2⟩ : Σ l, Fin (S l).length) = ⟨j, b.val.val.2⟩ at h₂
    have hij : i = j := congrArg Sigma.fst h₁
    subst j
    have hab := eq_of_heq (Sigma.mk.inj_iff.mp h₁).2
    have hab' := eq_of_heq (Sigma.mk.inj_iff.mp h₂).2
    have hq : a = b := Subtype.ext (Subtype.ext (Prod.ext hab hab'))
    subst b
    rfl
  · intro q
    obtain ⟨⟨i, a⟩, ha⟩ := (e).surjective q.val.val.1
    obtain ⟨⟨j, b⟩, hb⟩ := (e).surjective q.val.val.2
    have h := (blockDiagonal_invertedPair_iff B S σ i j a b).mp (by
      rw [ha, hb]
      exact ⟨q.val.property, q.property⟩)
    obtain ⟨rfl, hab, hba⟩ := h
    let q' : InvertedPair (S i) (σ i) := ⟨⟨(a, b), hab⟩, hba⟩
    exact ⟨⟨i, q'⟩, Subtype.ext (Subtype.ext (Prod.ext ha hb))⟩

theorem blockDiagonalPermutedSize (i : Fin B.length) (a : Fin (S i).length) :
    (permutedShape (B.flatten S) τ).size (e ⟨i, a⟩) = (permutedShape (S i) (σ i)).size a := by
  change (B.flatten S).size (τ⁻¹ (e ⟨i, a⟩)) = (S i).size ((σ i)⁻¹ a)
  rw [blockDiagonalPermutation_symm_apply, B.flatten_size_flattenBlockEquiv]

/-- Every scalar integration coordinate of the block-diagonal permutation belongs to the
permutation inside one outer block. -/
def blockDiagonalInversionCoordinatesEquiv :
    (Σ i, InversionCoordinates (S i) (σ i)) ≃ InversionCoordinates (B.flatten S) τ :=
  (Equiv.sigmaAssoc (fun i (q : InvertedPair (S i) (σ i)) =>
    Fin ((permutedShape (S i) (σ i)).size q.val.val.1) ×
      Fin ((permutedShape (S i) (σ i)).size q.val.val.2))).symm.trans
    (Equiv.sigmaCongr (blockDiagonalInvertedPairEquiv B S σ) fun ⟨i, q⟩ =>
      (finCongr (blockDiagonalPermutedSize B S σ i q.val.val.1).symm).prodCongr
        (finCongr (blockDiagonalPermutedSize B S σ i q.val.val.2).symm))

open MeasureTheory

private theorem measurePreserving_piUncurry' {I : Type*} {K : I → Type*}
    [Fintype I] [∀ i, Fintype (K i)] {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : I) (_ : K i) => X)).symm
      (Measure.pi fun i => Measure.pi fun _ : K i => μ)
      (Measure.pi fun _ : Σ i, K i => μ) := by
  let e' := MeasurableEquiv.piCurry (fun (i : I) (_ : K i) => X)
  let μ₀ := Measure.pi fun i => Measure.pi fun _ : K i => μ
  refine ⟨e'.symm.measurable, (Measure.pi_eq (fun s hs => ?_)).symm⟩
  change (Measure.map e'.symm μ₀) (Set.univ.pi s) = _
  rw [e'.symm.map_apply (μ := μ₀) (Set.univ.pi s)]
  have he : e'.symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi fun j => s ⟨i, j⟩) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h i j => h ⟨i, j⟩, fun h q => h q.1 q.2⟩
  rw [he, Measure.pi_pi, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _

variable {p : ℕ} [Fact p.Prime] {F : PadicField p} [MeasurableSpace F.Carrier]

/-- Read the inversion coordinate functions separately in each outer block. -/
def blockDiagonalInversionCoordinateFunctions :
    (InversionCoordinates (B.flatten S) τ → F.Carrier) ≃ᵐ
      (∀ i, InversionCoordinates (S i) (σ i) → F.Carrier) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Σ i, InversionCoordinates (S i) (σ i) => F.Carrier)
    (blockDiagonalInversionCoordinatesEquiv B S σ).symm).trans
      (MeasurableEquiv.piCurry (fun (i : Fin B.length) (_ : InversionCoordinates (S i) (σ i)) =>
        F.Carrier))

/-- The product Haar measure on the fine inversion coordinates is the product of the measures
on the coordinates of the inner permutations, with their original scales. -/
theorem measurePreserving_blockDiagonalInversionCoordinateFunctions
    (μ : Measure F.Carrier) [SigmaFinite μ] :
    MeasurePreserving (blockDiagonalInversionCoordinateFunctions (F := F) B S σ)
      (Measure.pi fun _ : InversionCoordinates (B.flatten S) τ => μ)
      (Measure.pi fun i => Measure.pi fun _ : InversionCoordinates (S i) (σ i) => μ) :=
  (measurePreserving_piUncurry' μ).symm.comp (measurePreserving_piCongrLeft
    (fun _ : Σ i, InversionCoordinates (S i) (σ i) => μ)
    (blockDiagonalInversionCoordinatesEquiv B S σ).symm)

end InversionCoordinates

end Langlands.NormalizedIntertwining
