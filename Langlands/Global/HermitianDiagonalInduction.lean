import Langlands.Global.HermitianHyperbolicSplitting
import Langlands.Global.HermitianHyperbolicTransfer
import Langlands.Global.HermitianPlaneNullVolume
import Langlands.Global.HermitianPurePlaneVolume

/-! # Induction on the rank of a diagonal hermitian space -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Module
namespace Langlands.Global.WeilSiegel

section General
variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] (θ : AlgebraInvolution ℚ D) (c : ι → D)

/-- Only the zero vector has zero value for the diagonal pairing. -/
def IsAnisotropicDiagonal : Prop := ∀ x : ι → D, diagonalPair θ c x x = 0 → x = 0

variable [Module.Finite ℚ D]

/-- Finiteness at all plane levels follows from finiteness for the original
block and the diagonal forms obtained by adjoining a single unit coefficient. -/
theorem finitePlaneStabilizers_of_diagonal (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
    (hd : ∀ x : D, x ≠ 0 → IsUnit x)
    (hf : HasFiniteHaarDomain (diagonalIsometryDiagonal θ c).range)
    (hf' : ∀ d : Option ι → D, (∀ i, θ (d i) = d i) → (∀ i, IsUnit (d i)) →
      HasFiniteHaarDomain (diagonalIsometryDiagonal θ d).range)
    (i : rationalLevels θ) : HasFinitePlaneStabilizerVolume θ c (planeParameter θ i) := by
  by_cases hi : (i : D) = 0
  · rw [planeParameter,hi,neg_zero,smul_zero]
    exact hasFinitePlaneStabilizerVolume_zero θ c hc hu hf
  apply hasFinitePlaneStabilizerVolume_of_ne_zero θ c hu i hi hd
  apply hf'
  · rintro (_|k)
    · change θ (-(i : D)) = -(i : D)
      rw [map_neg,show θ (i:D) = (i:D) from sub_eq_zero.mp i.property]
    · exact hc k
  · rintro (_|k)
    · exact hd _ (neg_ne_zero.mpr hi)
    · exact hu k
end General

variable {D : Type} [DivisionRing D] [Algebra ℚ D] [Module.Finite ℚ D]
  (θ : AlgebraInvolution ℚ D) (hθ : θ.IsSecondKind)
  (ha : ∀ (κ : Type) [Fintype κ] (d : κ → D), (∀ i, θ (d i) = d i) → (∀ i, IsUnit (d i)) →
    IsAnisotropicDiagonal θ d → HasFiniteHaarDomain (diagonalIsometryDiagonal θ d).range)
  {ι : Type} [Fintype ι] (c : ι → D) (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
include hθ ha hc hu

/-- Reduction of finite covolume to anisotropic spaces over the same division algebra. -/
theorem hasFiniteHaarDomain_diagonal_of_anisotropic :
    HasFiniteHaarDomain (diagonalIsometryDiagonal θ c).range := by
  have hd (x : D) (hx : x ≠ 0) : IsUnit x := isUnit_iff_ne_zero.mpr hx
  induction n : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    by_cases hi : IsAnisotropicDiagonal θ c
    · exact ha ι c hc hu hi
    unfold IsAnisotropicDiagonal at hi
    push Not at hi
    obtain ⟨u,h₁,hne⟩ := hi
    obtain ⟨κ,hκ,d,e,hds,hdu,hcard,hpair⟩ :=
      exists_hyperbolic_splitting θ c hc hu ⟨u,hne,h₁⟩
    apply hasFiniteHaarDomain_diagonal_of_plane θ c d e hpair
    cases isEmpty_or_nonempty κ with
    | inl => exact hasFiniteHaarDomain_purePlane θ d hθ hd
    | inr =>
      apply hasFiniteHaarDomain_plane_of_stabilizers θ d hds hdu hθ hd
      apply finitePlaneStabilizers_of_diagonal θ d hds hdu hd
      · exact ih (Fintype.card κ) (by omega) d hds hdu rfl
      · intro d' hds' hdu'
        exact ih (Fintype.card (Option κ)) (by rw [Fintype.card_option]; omega) d' hds' hdu' rfl

/-- The same anisotropic input gives finite covolume for every rational
level stabilizer in a diagonal space extended by a hyperbolic plane. -/
theorem finitePlaneStabilizers_of_anisotropic (i : rationalLevels θ) :
    HasFinitePlaneStabilizerVolume θ c (planeParameter θ i) := by
  apply finitePlaneStabilizers_of_diagonal θ c hc hu (fun _ => isUnit_iff_ne_zero.mpr)
  · exact hasFiniteHaarDomain_diagonal_of_anisotropic θ hθ ha c hc hu
  · exact fun d hd hu' => hasFiniteHaarDomain_diagonal_of_anisotropic θ hθ ha d hd hu'

end Langlands.Global.WeilSiegel
