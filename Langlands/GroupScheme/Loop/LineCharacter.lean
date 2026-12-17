import Langlands.GroupScheme.Chevalley.UnipotentLine

/-! # Character of a subgroup preserving a coordinate line -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.GroupScheme.Loop

/-- If the image of `i` preserves a coordinate line on every test, the scalars of its
restricted action are the values of a single character of `H`. -/
theorem exists_lineCharacter (R : CommRingCat.{u}) (G H : GroupScheme (Spec R))
    (i : H ⟶ G) (n : ℕ) (j : Fin (n + 1)) (ρ : MatrixRepresentation G (Fin (n + 1)))
    (h : ∀ (T : Over (Spec R)) (x : T ⟶ G.X),
      x ∈ (SubgroupFunctor.range i).carrier T → ∃ u : Γ(T.left, ⊤)ˣ,
        (ρ.pointMatrix T x : Matrix (Fin (n + 1)) (Fin (n + 1)) Γ(T.left, ⊤)) *ᵥ
            Pi.single j 1 =
          (u : Γ(T.left, ⊤)) • (Pi.single j (1 : Γ(T.left, ⊤)) : Fin (n + 1) → Γ(T.left, ⊤))) :
    ∃ χ : H ⟶ (Gm (Spec R)).toGrp, ∀ (T : Over (Spec R)) (y : T ⟶ H.X),
      (ρ.pointMatrix T (y ≫ i.hom.hom) : Matrix (Fin (n + 1)) (Fin (n + 1)) Γ(T.left, ⊤)) *ᵥ
          Pi.single j 1 =
        (Gm.pointsEquiv (Spec R) T (y ≫ χ.hom.hom) : Γ(T.left, ⊤)) •
          (Pi.single j (1 : Γ(T.left, ⊤)) : Fin (n + 1) → Γ(T.left, ⊤)) := by
  have hline : (ρ.restrict i).PreservesCoordinateLine j := by
    intro T y
    rw [MatrixRepresentation.pointMatrix_restrict]
    exact h T _ (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
  refine ⟨(ρ.restrict i).coordinateLineCharacter j hline, fun T y => ?_⟩
  rw [MatrixRepresentation.coordinateLineCharacter_scalar,
    ← MatrixRepresentation.pointMatrix_restrict]
  exact (ρ.restrict i).coordinateLineScalar_spec j hline T y

end Langlands.GroupScheme.Loop
