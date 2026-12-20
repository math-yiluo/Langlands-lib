import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.Charts

/-! # Coordinate projections and finite generic fibres in projective space -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- A coordinate projection embeds its source as an open of a projective space
of one smaller relative dimension over the line. Coordinate avoidance on every
standard projective chart implies finiteness over the generic point. -/
def ProjectiveCoordinatesStatement : Prop :=
  ∀ (S : Scheme.{u}) [IrreducibleSpace S] (N : Type u) [Finite N],
    (∀ r : N, ∃ j : 𝔸(N; S) ⟶ ℙ(N; 𝔸(PUnit; S)), IsOpenImmersion j ∧
      j ≫ ℙ(N; 𝔸(PUnit; S)) ↘ 𝔸(PUnit; S) = AffineSpace.reindex (fun _ : PUnit ↦ r) S) ∧
    ∀ E : Set ℙ(N; S),
      (∀ (i : N) (r : {j : N // j ≠ i}), ∃ V : 𝔸(PUnit; S).Opens,
        (V : Set 𝔸(PUnit; S)).Nonempty ∧ ∀ x : 𝔸({j : N // j ≠ i}; S),
          ((ProjectiveSpace.standardOpenIso N S i).inv ≫
            (ProjectiveSpace.standardOpen N S i).ι) x ∈ E →
          AffineSpace.reindex (fun _ : PUnit ↦ r) S x ∉ V) →
        (E ∩ (ℙ(N; S) ↘ S) ⁻¹' {genericPoint S}).Finite

end Langlands.Geometry.Perverse
