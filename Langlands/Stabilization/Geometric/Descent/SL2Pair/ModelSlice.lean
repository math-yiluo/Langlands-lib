import Langlands.Stabilization.Geometric.Descent.SL2Pair.Height
import Langlands.Stabilization.Geometric.Descent.JordanSlice

/-! # The Jordan slice at the quarter turn -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open Langlands.GroupScheme.TorusExistence
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

variable (hc : CentralizerStatement) (h : Hilbert90Statement.{0})
    (hr : RestrictedProductStatement.{0}) (S : Finset (Place ℚ))
    (hj : JordanStatement.{0}) (hS : essentialPlaces ℚ ⊆ S)

local notation "G₀" => globalGroup ℚ h hr
local notation "H₀" => modelGlobal hc h hr
local notation "Z₀" => TrivialQuotient.globalTorus (globalGroup ℚ h hr)
local notation "W₀" => TrivialQuotient.globalTorus (modelGlobal hc h hr)
local notation "d₀" => modelDescendant hc h hr S
local notation "ι₀" => heightInclusion hc h hr S

/-- The semisimple slice with the identity identification of the two rank-zero tori. -/
def modelSlice : JordanSlice (d₀) (TrivialQuotient.globalCharacter (G₀))
    (TrivialQuotient.globalCharacter (H₀)) where
  s := rotationLift h hr S
  projects := TrivialQuotient.pointsAt S ((G₀).indices S ()) _
  semisimple := rotationLift_semisimple h hr S hj
  center := Iso.refl (trivialTorus ℚ).toGrp
  respects _ := TrivialQuotient.hom_ext _ _
  character _ := rfl
  height y := (heightInclusion hc h hr S y).property

local notation "J₀" => modelSlice hc h hr S hj

theorem modelSlice_point (y : (W₀).domain S ((H₀).indices S ())) :
    (J₀).point y = rotationLift h hr S * (ι₀) y := rfl

theorem modelSlice_injective : Function.Injective (J₀).point := by
  intro a b he
  rw [modelSlice_point, modelSlice_point] at he
  exact heightInclusion_injective hc h hr S (mul_left_cancel he)

theorem modelSlice_shear : (J₀).point (modelOrbit hc h hr S hj hS).heightPoint =
    (quarterTurnOrbit h hr S hj hS).heightPoint := height_jordan hc h hr S hj hS

theorem heightInclusion_commute (g : (W₀).domain S ((H₀).indices S ())) :
    Commute (rotationLift h hr S) ((ι₀) g) := by
  have he := (mem_localLifts (TrivialQuotient.globalExtension (G₀))
    (j := (G₀).indices S ()) ((G₀).rationalAt S () (c ℚ)) _).mp ((d₀).inclusion_mem g.val)
  rw [TrivialQuotient.pointsAt] at he
  exact Subtype.ext he.eq

private theorem conj_mul_image {A B : Type} [Group A] [Group B] (i : A →* B)
    (s : B) (g y : A) (hc : Commute s (i g)) :
    s * i (MulAut.conj g y) = MulAut.conj (i g) (s * i y) := by
  rw [MulAut.conj_apply, MulAut.conj_apply]
  simp only [map_mul, map_inv, ← mul_assoc, hc.eq]

theorem modelSlice_conj (g y : (W₀).domain S ((H₀).indices S ())) :
    (J₀).point (MulAut.conj g y) = MulAut.conj ((ι₀) g) ((J₀).point y) := by
  exact conj_mul_image (ι₀) (rotationLift h hr S) g y (heightInclusion_commute hc h hr S g)

theorem modelSlice_shear_orbit (g : (W₀).domain S ((H₀).indices S ())) :
    (⟨(G₀).indices S (), ((J₀).point
      (MulAut.conj g (modelOrbit hc h hr S hj hS).heightPoint)).val⟩ : (G₀).Points S) ∈
        (quarterTurnOrbit h hr S hj hS).orbitalClass.val := by
  rw [modelSlice_conj, modelSlice_shear]
  refine ⟨1, (ι₀) g, ?_⟩
  rw [map_one, one_mul]
  rfl

end Langlands.Stabilization.Geometric.Descent.SL2Pair
