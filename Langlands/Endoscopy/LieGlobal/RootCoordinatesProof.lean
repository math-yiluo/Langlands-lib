import Langlands.Endoscopy.LieGlobal.RootCoordinates
import Langlands.GroupScheme.Rational.RootSupportFiniteness
import Langlands.GroupScheme.Rational.PositiveRootInduction
import Langlands.GroupScheme.Rational.RelativeRootNegationProof
import Langlands.GroupScheme.Dynamic.WeightExclusion

/-! # Weight coordinates for the omitted simple root -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme

universe u

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)

variable [Fintype (simpleRelativeRoots i ν)]

private theorem positive_expansion {χ : characterLattice T} (hχ : χ ∈ positiveRelativeRoots i ν) :
    ∃ d : simpleRelativeRoots i ν → ℕ, χ = rootSum d := by
  classical
  refine positiveRelativeRoots_induction i ν
    (P := fun β => ∃ d : simpleRelativeRoots i ν → ℕ, β = rootSum d)
    ?_ ?_ hχ
  · intro β hβ
    refine ⟨Pi.single ⟨β, hβ⟩ 1, ?_⟩
    simp [rootSum, Pi.single_apply, ite_smul]
  · intro β hβ δ hδ hd he
    obtain ⟨d, rfl⟩ := hd
    obtain ⟨e, rfl⟩ := he
    exact ⟨d + e, by simp [rootSum, add_smul, Finset.sum_add_distrib]⟩

private theorem signed_expansion (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (χ : characterLattice T) (hw : weightSpace i χ ≠ ⊥) :
    ∃ d : simpleRelativeRoots i ν → ℕ, -χ = rootSum d ∨ χ = rootSum d := by
  by_cases h : χ = 0
  · exact ⟨0, Or.inr (by simp [h, rootSum])⟩
  have hχ := (mem_relativeRoots (i := i)).mpr ⟨h, hw⟩
  rcases lt_or_gt_of_ne (hν χ hχ) with hn | hp
  · have hneg := relativeRootNegation k G hG T i hi χ hχ
    obtain ⟨d, hd⟩ := positive_expansion i ν (χ := -χ)
      ⟨hneg, by simpa using neg_pos.mpr hn⟩
    exact ⟨d, Or.inl hd⟩
  · obtain ⟨d, hd⟩ := positive_expansion i ν (χ := χ) ⟨hχ, hp⟩
    exact ⟨d, Or.inr hd⟩

private theorem wall_pairing (α : simpleRelativeRoots i ν)
    (d : simpleRelativeRoots i ν → ℕ) {ζ : cocharacterLattice T}
    (hζ : IsStandardCocharacter i ν (simpleRelativeRoots i ν \ {α.val}) ζ) :
    latticePairing T (rootSum d) ζ = (d α : ℤ) * latticePairing T α.val ζ := by
  classical
  rw [rootSum, map_sum, LinearMap.sum_apply, Finset.sum_eq_single α]
  · simp
  · intro β _ hβα
    have h := hζ.2.1 β.val ⟨β.property, fun he => hβα (Subtype.ext he)⟩
    simp [h]
  · exact fun h => (h (Finset.mem_univ _)).elim

variable [LocallyOfFiniteType G.X.hom]

private theorem weight_basis (hT : IsSplitTorus T.toGrp) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k (Additive (lieKernel G k)))
      (w : Fin n → characterLattice T), ∀ l, b l ∈ weightSpace i (w l) := by
  classical
  let J := Σ χ : characterLattice T, Fin (Module.finrank k (weightSpace i χ))
  have h := isInternal_weightSpace_of_isSplitTorus k G T hT i
  let B : Module.Basis J k (Additive (lieKernel G k)) :=
    h.collectedBasis (fun χ => Module.finBasis k (weightSpace i χ))
  let : Finite J := Module.Finite.finite_basis B
  let := Fintype.ofFinite J
  let e := Fintype.equivFin J
  refine ⟨_, B.reindex e, fun l => (e.symm l).1, fun l => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact h.collectedBasis_mem (fun χ => Module.finBasis k (weightSpace i χ)) _

private theorem outside_wall (hT : IsSplitTorus T.toGrp)
    {n : ℕ} (b : Module.Basis (Fin n) k (Additive (lieKernel G k)))
    (w : Fin n → characterLattice T) (hw : ∀ l, b l ∈ weightSpace i (w l))
    (m : Fin n → simpleRelativeRoots i ν → ℕ)
    (hm : ∀ l, -w l = rootSum (m l) ∨ w l = rootSum (m l))
    (α : simpleRelativeRoots i ν) (X : Additive (lieKernel G k))
    (hX : X.toMul.val ∉ (standardParabolic i ν (simpleRelativeRoots i ν \ {α.val})).carrier _) :
    ∃ l, b.repr X l ≠ 0 ∧ 0 < m l α ∧ -w l = rootSum (m l) := by
  by_contra h
  apply hX
  apply (mem_standardParabolic i ν).mpr
  intro ζ hζ
  apply (mem_nonnegativeWeightSpan_iff_mem_parabolic hT i ζ X).mp
  rw [← b.sum_repr X]
  apply Submodule.sum_mem
  intro l _
  by_cases hl : b.repr X l = 0
  · simp [hl]
  apply Submodule.smul_mem
  have hα := hζ.2.2 α.val α.property (fun he => he.2 rfl)
  have hn : 0 ≤ latticePairing T (w l) ζ := by
    have hp := wall_pairing i ν α (m l) hζ
    rcases hm l with hneg | hpos
    · have hz : m l α = 0 :=
        Nat.eq_zero_of_not_pos fun ha => h ⟨l, hl, ha, hneg⟩
      rw [← hneg, hz] at hp
      have he : latticePairing T (w l) ζ = 0 := by simpa using hp
      exact he.ge
    · rw [hpos, hp]
      exact mul_nonneg (Int.natCast_nonneg _) hα.le
  have hle : weightSpace i (w l) ≤ nonnegativeWeightSpan i ζ :=
    le_iSup₂_of_le (w l) hn le_rfl
  exact hle (hw l)

theorem rootCoordinates : RootCoordinatesStatement.{u} := by
  intro k _ G _ _ hG T i hi ν hν _
  obtain ⟨n, b, w, hw⟩ := weight_basis i hi.1.1
  have hne (l : Fin n) : weightSpace i (w l) ≠ ⊥ := by
    intro he
    apply b.ne_zero l
    simpa [he] using hw l
  choose m hm using fun l => signed_expansion i ν hG hi hν (w l) (hne l)
  exact ⟨n, b, w, m, hw, hm, outside_wall i ν hi.1.1 b w hw m hm⟩

end Langlands.Endoscopy.LieGlobal
