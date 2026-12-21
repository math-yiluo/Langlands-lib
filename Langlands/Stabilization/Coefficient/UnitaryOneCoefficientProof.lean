import Langlands.Stabilization.Coefficient.UnitaryOneCoefficient
import Langlands.Stabilization.Coefficient.SimpleValuesProof
import Langlands.Stabilization.Coefficient.UnitaryOneDatumProof
import Langlands.Stabilization.Coefficient.UnitaryOneCentresProof
import Langlands.Stabilization.Coefficient.FixedCoordinatesProof
import Langlands.Stabilization.Coefficient.KerOneProof

/-! # Global twisted coefficients for standard base change from the unitary torus -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Parameter

private theorem unitary_sign_ne_one (θ : ComplexGL 2 ≃* ComplexGL 2) :
    Doubling.graph θ (unitaryPair (-1) (-1)) ≠ 1 := by
  intro he
  have hp := (map_eq_one_iff _ (Doubling.graph_injective θ)).mp he
  have hu := (UnitaryOne.unitaryPair_injective (hp.trans UnitaryOne.unitaryPair_one.symm)).1
  have hem : (-1 : ℂ) = 1 := congrArg Units.val hu
  norm_num at hem

private theorem unitaryOneValues {F : Type} [Field F] [NumberField F]
    {E : IntermediateField F (AlgebraicClosure F)} (hE : Module.finrank F E = 2)
    {R : SimpleTwist (Gal(AlgebraicClosure F/F)) 2} (hg : SimpleGeometry R)
    (hs : ∀ z, z ∈ fixedH R.D ↔ z = 1 ∨ z = Doubling.graph R.θ (unitaryPair (-1) (-1)))
    (A : GlobalData F R.D) (hc : UnitaryOneCoordinates E R A) : SimpleValues R A := by
  obtain ⟨_, hG, hH, e, _, _, _, _, hp, u, hu⟩ := hc
  have hi : E.fixingSubgroup.index = 2 := (E.finrank_eq_fixingSubgroup_index _).symm.trans hE
  refine simpleValues_of_neg kerOneFacts fixedCoordinates A hg
    (unitary_sign_ne_one R.θ) hs ?_ ?_ u ?_
  · apply isCyclic_of_prime_card (p := 2)
    rw [← Subgroup.index_eq_card, hG, hi]
  · apply isCyclic_of_prime_card (p := 2)
    rw [← Subgroup.index_eq_card, hH, hi]
  · intro x
    have hx : A.G.splitMap (e (u x, 0)) = x := u.injective ((hu (u x) 0).trans (add_zero _))
    apply u.injective
    calc
      u (A.θ x) = u (A.θ (A.G.splitMap (e (u x, 0)))) := congrArg u (congrArg A.θ hx.symm)
      _ = u (A.G.splitMap (A.pull (e (u x, 0)))) := congrArg u (A.descends _)
      _ = u (A.G.splitMap (e (-0, -u x))) := congrArg u (congrArg A.G.splitMap (hp _ _))
      _ = -0 + -u x := hu _ _
      _ = -u x := by rw [neg_zero, zero_add]
      _ = u (-x) := (map_neg u x).symm

/-- Standard base change from the unitary torus has coefficients one half in the
Mœglin–Waldspurger and Arthur conventions and one in the Kottwitz–Shelstad convention. -/
theorem unitaryOneCoefficient : UnitaryOneCoefficientStatement := by
  intro F _ _ E hE
  constructor
  · obtain ⟨R, hR⟩ := (unitaryOneDatum E hE).1
    obtain ⟨_, _, _, _, _, A, hA⟩ := unitaryOneCentres E hE R hR
    exact ⟨R, A, hR, hA⟩
  · intro R hR A hA
    obtain ⟨hg, _, _, _, hs, _⟩ := unitaryOneCentres E hE R hR
    exact unitaryOneValues hE hg hs A hA

end Langlands.Stabilization.Coefficient
