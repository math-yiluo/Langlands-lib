import Langlands.Endoscopy.GenericIntertwining.QuadraticRootBasis
import Langlands.Weil.Representation.Induction

/-! # Triangular coordinates for induction from a subgroup of index two -/

namespace Langlands.Endoscopy.GenericIntertwining

open ArtinBlocks
universe u v

/-- A diagonal in coordinates ordered by an integer height. Entries of the
same height are independent modulo entries at strictly greater height. -/
def UnitaryBlocks.TriangularCoordinates {V : Type v} [AddCommGroup V] [Module ℂ V]
    {ι : Type} (A : Module.End ℂ V) (d : ι → ℂ) : Prop :=
  ∃ (h : ι → ℤ) (r : V ≃ₗ[ℂ] (ι → ℂ)),
    ∀ v i, (∀ j, h i < h j → r v j = 0) → r (A v) i = d i * r v i

open UnitaryBlocks

/-- Sort triangular coordinates, and compute them in the two cosets of
an index two subgroup for the actual induced representation. -/
def UnitaryInductionDiagonalStatement : Prop :=
  (∀ {V : Type v} [AddCommGroup V] [Module ℂ V] {ι T : Type} (A : Module.End ℂ V)
    (s : Finset T) (d : ↥s → ℂ) (f : ι ≃ ↥s),
    TriangularCoordinates A (fun i => d (f i)) → DiagonalOn A s d) ∧
  ∀ {G : Type u} [Group G] (H : Subgroup G) [H.FiniteIndex], H.index = 2 →
  ∀ (V : FiniteRepresentation.{0,u,v} ℂ H) (w : G) {ι : Type},
    (∀ (s : G), s ∉ H → ∀ (hw : w ∈ H) (hc : s * w * s⁻¹ ∈ H) (a b : ι → ℂ),
      TriangularCoordinates (V.representation ⟨w,hw⟩) a →
      TriangularCoordinates (V.representation ⟨s * w * s⁻¹,hc⟩) b →
      TriangularCoordinates ((FiniteRepresentation.induce H V).representation w)
        (fun j : Bool × ι => if j.1 then b j.2 else a j.2)) ∧
    (w ∉ H → ∀ (h₂ : w ^ 2 ∈ H) (a : ι → ℂˣ),
      TriangularCoordinates (V.representation ⟨w ^ 2,h₂⟩) (fun i => (a i : ℂ) ^ 2) →
      TriangularCoordinates ((FiniteRepresentation.induce H V).representation w)
        (fun j : Bool × ι => if j.1 then -(a j.2 : ℂ) else (a j.2 : ℂ)))

end Langlands.Endoscopy.GenericIntertwining
