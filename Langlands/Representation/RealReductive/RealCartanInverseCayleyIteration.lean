import Langlands.Representation.RealReductive.RealCartanInverseCayleySplit
import Langlands.Representation.RealReductive.RealCartanInverseCayleyTransport

/-! # Successive inverse Cayley transforms -/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}

private theorem mem_inverseCayleyCartan_splitPart_iff
    {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
    (X : R.lieAlgebra) :
    X ∈ ((P.inverseCayleyCartan hh.1).toSubmodule ⊓ R.pSpace) ↔
      ∃ Z : h, (Z : R.lieAlgebra) = X ∧ X ∈ R.pSpace ∧ (α Z).re = 0 := by
  rw [P.inverseCayleyCartan_splitPart hh]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨⟨Y.1, Y.2.1⟩, rfl, Y.2.2, hY⟩
  · rintro ⟨Z, rfl, hp, hZ⟩
    exact ⟨⟨Z, Z.property, hp⟩, hZ, rfl⟩

/-- Successive inverse Cayley transforms in a family of commuting real-root
triples replace their split directions by the compact directions. The new
split part is the common kernel in the original split part. -/
theorem exists_iteratedInverseCayleyCartan_of_commuting (n : ℕ) (hh : R.IsThetaStableCartan h)
    (α : Fin n → h →ₗ[ℝ] ℂ) (P : ∀ i, R.RealCartanRootTriple h (α i))
    (hcommute : ∀ ⦃i j⦄, i ≠ j → ⁅(P i).compactDirection, (P j).positive⁆ = 0) :
    ∃ C : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan C ∧
      (∀ X : R.lieAlgebra, X ∈ C ↔
        ∃ Z : h, (∀ i, (α i Z).re = 0) ∧ ∃ r : Fin n → ℝ,
          X = (Z : R.lieAlgebra) + ∑ i, r i • (P i).compactDirection) ∧
      (∀ X : R.lieAlgebra, X ∈ (C.toSubmodule ⊓ R.pSpace) ↔
        ∃ Z : h, (Z : R.lieAlgebra) = X ∧ X ∈ R.pSpace ∧ ∀ i, (α i Z).re = 0) ∧
      Module.finrank ℝ ↥(C.toSubmodule ⊓ R.pSpace) + n =
        Module.finrank ℝ ↥(h.toSubmodule ⊓ R.pSpace) := by
  induction n generalizing h with
  | zero =>
    refine ⟨h, hh, ?_, ?_, Nat.add_zero _⟩
    · intro X
      constructor
      · intro hX
        exact ⟨⟨X, hX⟩, fun i => i.elim0, Fin.elim0, by simp⟩
      · rintro ⟨Z, _, r, hX⟩
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hX
        rw [hX]
        exact Z.property
    · intro X
      constructor
      · rintro ⟨hX, hp⟩
        exact ⟨⟨X, hX⟩, rfl, hp, fun i => i.elim0⟩
      · rintro ⟨Z, rfl, hp, _⟩
        exact ⟨Z.property, hp⟩
  | succ n ih =>
    let C := (P 0).inverseCayleyCartan hh.1
    have hC : R.IsThetaStableCartan C := (P 0).isThetaStableCartan_inverseCayleyCartan hh
    let pr := (P 0).inverseCayleyKernelProjection hh.1
    let β (j : Fin n) := (α j.succ).comp pr
    let Q (j : Fin n) : R.RealCartanRootTriple C (β j) :=
      (P 0).inverseCayleyTransportTriple hh.1 (P j.succ)
        (hcommute (Fin.succ_ne_zero j).symm)
    have hQ : ∀ ⦃j k⦄, j ≠ k → ⁅(Q j).compactDirection, (Q k).positive⁆ = 0 := by
      intro j k hjk
      exact hcommute (fun he => hjk (Fin.succ_injective _ he))
    obtain ⟨D, hD, hmem, hsplit, hdim⟩ := ih hC β Q hQ
    refine ⟨D, hD, ?_, ?_, ?_⟩
    · intro X
      rw [hmem]
      constructor
      · rintro ⟨Y, hY, r, hX⟩
        obtain ⟨Z, hZ, a, hYZ⟩ := ((P 0).mem_inverseCayleyCartan hh.1 Y).mp Y.property
        have hpr : pr Y = Z := (P 0).inverseCayleyKernelProjection_apply hh.1 Y Z a hYZ
        have htail (j : Fin n) : (α j.succ Z).re = 0 := by
          simpa only [β, LinearMap.comp_apply, hpr] using hY j
        refine ⟨Z, Fin.cases hZ htail, Fin.cons a r, ?_⟩
        rw [Fin.sum_univ_succ, hX, hYZ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        change (Z : R.lieAlgebra) + a • (P 0).compactDirection +
          (∑ j : Fin n, r j • (P j.succ).compactDirection) =
            (Z : R.lieAlgebra) + (a • (P 0).compactDirection +
              ∑ j : Fin n, r j • (P j.succ).compactDirection)
        exact add_assoc _ _ _
      · rintro ⟨Z, hZ, r, hX⟩
        let Y : C := ⟨(Z : R.lieAlgebra) + r 0 • (P 0).compactDirection,
          ⟨Z, hZ 0, r 0, rfl⟩⟩
        have hpr : pr Y = Z := (P 0).inverseCayleyKernelProjection_apply hh.1 Y Z (r 0) rfl
        refine ⟨Y, fun j => ?_, fun j => r j.succ, ?_⟩
        · simpa only [β, LinearMap.comp_apply, hpr] using hZ j.succ
        · rw [hX, Fin.sum_univ_succ, ← add_assoc]
          rfl
    · intro X
      rw [hsplit]
      constructor
      · rintro ⟨Y, hYX, hp, hY⟩
        obtain ⟨Z, hZY, _, hZ⟩ := (mem_inverseCayleyCartan_splitPart_iff (P 0) hh Y).mp
          ⟨Y.property, hYX ▸ hp⟩
        have hpr : pr Y = Z :=
          (P 0).inverseCayleyKernelProjection_apply hh.1 Y Z 0 (by simpa using hZY.symm)
        refine ⟨Z, hZY.trans hYX, hp, Fin.cases hZ (fun j => ?_)⟩
        simpa only [β, LinearMap.comp_apply, hpr] using hY j
      · rintro ⟨Z, rfl, hp, hZ⟩
        have hmem : (Z : R.lieAlgebra) ∈ C :=
          ((P 0).mem_inverseCayleyCartan hh.1 Z).mpr ⟨Z, hZ 0, 0, by simp⟩
        let Y : C := ⟨Z, hmem⟩
        have hpr : pr Y = Z :=
          (P 0).inverseCayleyKernelProjection_apply hh.1 Y Z 0 (by simp [Y])
        refine ⟨Y, rfl, hp, fun j => ?_⟩
        simpa only [β, LinearMap.comp_apply, hpr] using hZ j.succ
    · rw [Nat.add_succ, hdim]
      exact (P 0).finrank_inverseCayleyCartan_splitPart hh

/-- Two Cartan roots are strongly orthogonal if their sum and difference
are neither zero nor roots. -/
def AreStronglyOrthogonalCartanRoots (R : RealReductiveGroup A G)
    (h : LieSubalgebra ℝ R.lieAlgebra) (α β : h →ₗ[ℝ] ℂ) : Prop :=
  α + β ≠ 0 ∧ α - β ≠ 0 ∧ ¬ R.IsCartanRoot h (α + β) ∧ ¬ R.IsCartanRoot h (α - β)

/-- For a strongly orthogonal family of real roots, the inverse Cayley
transforms produce a Cartan whose split part has codimension equal to the
number of roots. -/
theorem exists_iteratedInverseCayleyCartan (n : ℕ) (hh : R.IsThetaStableCartan h)
    (α : Fin n → h →ₗ[ℝ] ℂ) (P : ∀ i, R.RealCartanRootTriple h (α i))
    (hreal : ∀ i, R.IsRealCartanRoot h (α i))
    (horth : Pairwise fun i j => R.AreStronglyOrthogonalCartanRoots h (α i) (α j)) :
    ∃ C : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan C ∧
      (∀ X : R.lieAlgebra, X ∈ C ↔
        ∃ Z : h, (∀ i, (α i Z).re = 0) ∧ ∃ r : Fin n → ℝ,
          X = (Z : R.lieAlgebra) + ∑ i, r i • (P i).compactDirection) ∧
      (∀ X : R.lieAlgebra, X ∈ (C.toSubmodule ⊓ R.pSpace) ↔
        ∃ Z : h, (Z : R.lieAlgebra) = X ∧ X ∈ R.pSpace ∧ ∀ i, (α i Z).re = 0) ∧
      Module.finrank ℝ ↥(C.toSubmodule ⊓ R.pSpace) + n =
        Module.finrank ℝ ↥(h.toSubmodule ⊓ R.pSpace) := by
  refine exists_iteratedInverseCayleyCartan_of_commuting n hh α P (fun i j hij => ?_)
  obtain ⟨ha, hs, hna, hns⟩ := horth hij
  exact (P i).lie_compactDirection_positive_eq_zero_of_strong_orthogonality
    (P j) (hreal i) (hreal j) ha hs hna hns

end Langlands.RealReductive.RealReductiveGroup
