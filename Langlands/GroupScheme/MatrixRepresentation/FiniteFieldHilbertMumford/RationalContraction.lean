import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.OptimalFamily
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.OptimalDescent
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.LaurentBaseChange
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumfordStatement

/-! # Descent of contraction to a perfect ground field -/

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace Langlands.GroupScheme.MatrixRepresentation

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [PerfectField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} {n : ℕ}

local notation "K" => AlgebraicClosure k
local notation "S" => Spec (CommRingCat.of K)
local notation "b" => algebraBaseMap k K
local notation "GK" => Functor.obj (GroupScheme.baseChange b) G

/-- A geometrically contracting cocharacter of a connected reductive group
yields a rational contraction of a ground-field vector over a perfect field. -/
theorem hasRationalLaurentContraction_of_geometricContraction
    (hG : IsConnectedReductive G) (ρ : MatrixRepresentation G (Fin n)) (v : Fin n → k)
    (hSeed : ∃ χ : (Gm S).toGrp ⟶ GK,
      (ρ.baseChange b).CocharacterOrbitOrderAtLeast χ (fun j => algebraMap k K (v j)) 1) :
    ρ.HasRationalLaurentContraction v := by
  let _ : IsGalois k K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨Ω, hne, hOrder, hstable, hgal, huniq⟩ :=
    exists_geometric_optimal_cocharacter_family hG ρ v hSeed
  obtain ⟨χ, hχ⟩ := exists_cocharacter_baseChange_mem_of_optimal_properties
    hG Ω hne hstable hgal huniq
  have h := hOrder (Dynamic.baseChangeCocharacter b χ) hχ
  refine ⟨χ, fun j m hm => ?_⟩
  have hCoeff := h j m (lt_of_le_of_lt hm (by norm_num))
  rw [cocharacterOrbitVector_baseChange] at hCoeff
  change (LaurentGaloisDescent.extend k K (ρ.cocharacterOrbitVector χ v j)).coeff m = 0 at hCoeff
  rw [LaurentGaloisDescent.coeff_extend] at hCoeff
  exact (algebraMap k K).injective (hCoeff.trans (map_zero _).symm)

end Langlands.GroupScheme.MatrixRepresentation
