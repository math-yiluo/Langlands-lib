import Langlands.Endoscopy.Weighted.HyperspecialExponential.Coordinates
import Langlands.Endoscopy.Weighted.HyperspecialExponential.Group
import Langlands.Endoscopy.Weighted.HyperspecialExponential.Characters

/-! # The adjoint criterion for integral exponentials -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.IntegralExponential

open GroupScheme GroupScheme.Lie

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom]

local instance : LieRing (Additive (lieKernel G F)) :=
  instAffineKernelLieRing (R := CommRingCat.of F) (A := F) G

/-- An exponential pair meets the integral group exactly when the Lie
bracket with its tangent preserves the integral Lie lattice. -/
theorem bracket_iff_integral (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G) (hM : IsReductive M.group)
    (hb : WaldspurgerGroupBound F G) {X : Additive (lieKernel G F)} {g : rationalPoints G}
    (ht : IsTopNilpotent G X) (hx : IsLieExponential G X g) :
    (∀ Y ∈ hyperspecialLattice M, ⁅X, Y⁆ ∈ hyperspecialLattice M) ↔ g ∈ M.integralPoints := by
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨c, hc⟩ := exists_coordinates M hM
  obtain ⟨e, -, he, hp⟩ := dimension_bound hb
  let ρ := adjointRepresentation c
  have hi := integral_iff (B := ρ.rationalMatrix g) (ht _ ρ) he hp (hx _ ρ)
  rw [← integral_differential_iff M c hc X, hi]
  have ha := integral_adjoint_of_mem M c hc
  refine ⟨mem_integralPoints hG c M hM ha (mem_normKernel hb ht hx), fun hg => ?_⟩
  exact ⟨ha g hg, by rw [← map_inv]; exact ha g⁻¹ (inv_mem hg)⟩

end Langlands.Endoscopy.Weighted.IntegralExponential
