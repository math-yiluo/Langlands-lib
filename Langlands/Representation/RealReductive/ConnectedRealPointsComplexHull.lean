import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.InnerTypeConnectedProof

/-! # The complex hull of a real reductive group -/

noncomputable section

open scoped TensorProduct
open Langlands.ComplexUnitZariskiClosure

open private realComponentImage complexHull_real Langlands.RealReductive.complexHull_conj from
  Langlands.Representation.RealReductive.InnerTypeConnectedProof

namespace Langlands.RealReductive

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

local notation "B" => ℂ ⊗[ℝ] A
local notation "b" => Module.Basis.baseChange ℂ (Module.finBasis ℝ A)
local notation "j" => (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] B)
local notation "jˣ" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom (j : A →ₐ[ℝ] B)))

/-- The complex Zariski closure of the image of the identity component of the
real hull in the units of the complexified algebra. -/
def RealReductiveGroup.complexHull : Subgroup Bˣ := subgroup b (realComponentImage R)

/-- For a group with connected real points, the real units in its complex hull
are exactly its real hull. -/
theorem RealReductiveGroup.includeRight_mem_complexHull_iff
    (h : R.IsConnectedRealPoints) (u : Aˣ) :
    jˣ u ∈ R.complexHull ↔ u ∈ R.hull :=
  complexHull_real R h u

/-- The complex hull is stable under coefficient conjugation. -/
theorem RealReductiveGroup.complexHull_conj {u : Bˣ} (hu : u ∈ R.complexHull) :
    Units.map (Algebra.TensorProduct.map Complex.conjAe.toAlgHom
      (AlgHom.id ℝ A)).toMonoidHom u ∈ R.complexHull :=
  Langlands.RealReductive.complexHull_conj R hu

end Langlands.RealReductive
