import Langlands.Endoscopy.Packet.WeightString
import Langlands.VirtualRepresentation.Weil.Twist

/-! # Conjugate duality and the half-integral twists of Weil classes -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil Langlands.FiniteRepresentation
universe u v
variable {G : Type u} [Group G]

private theorem dual_restrict_twist (c : G →* G) (χ ξ : G →* ℂˣ)
    (h : ∀ w, χ (c w⁻¹) = ξ w) (C : IsomorphismClasses.{0,u,v} ℂ G) :
    dualClass (restrictClass c (twistClass χ C)) = twistClass ξ (dualClass (restrictClass c C)) := by
  induction C using Quotient.inductionOn with | h A
  refine Quotient.sound ⟨Representation.Equiv.mk (LinearEquiv.refl ℂ _) ?_⟩
  intro w
  apply LinearMap.ext
  intro ℓ
  apply LinearMap.ext
  intro x
  change Module.Dual ℂ A.obj at ℓ
  change ℓ ((χ (c w⁻¹) : ℂ) • A.representation (c w⁻¹) x) =
    (ξ w : ℂ) * ℓ (A.representation (c w⁻¹) x)
  rw [h, map_smul]
  rfl

/-- The positive square root of the Weil norm as a complex unit character. -/
def WeilNorm.halfCharacter [TopologicalSpace G] [IsTopologicalGroup G] (ν : WeilNorm G) : G →ₜ* ℂˣ where
  toFun w := Units.mk0 (ν.half w : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ν.positive w)).ne')
  map_one' := by apply Units.ext; simp
  map_mul' x y := by apply Units.ext; simp
  continuous_toFun := by
    have hc := Complex.continuous_ofReal.comp ν.half.continuous
    exact Units.continuous_iff.mpr ⟨hc, hc.inv₀ (fun x =>
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ν.positive x)).ne')⟩

namespace QuadraticWeilLift
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (s : QuadraticWeilLift F E) (b : IrreducibleBasis.{u,v} (weilSubgroup F E))

theorem conjugateDual_twist (χ ξ : weilSubgroup F E →ₜ* ℂˣ)
    (h : ∀ w, χ (s.action w⁻¹) = ξ w) :
    s.conjugateDual (twistBasisEquiv χ b) = twistBasisEquiv ξ (s.conjugateDual b) := by
  apply ExactCoefficients.basis_ext
  apply forgetPropertyClass_injective _
  change underlyingClass _ (s.conjugateDual (twistBasisEquiv χ b)) =
    underlyingClass _ (twistBasisEquiv ξ (s.conjugateDual b))
  rw [conjugateDual_class, underlyingClass_twistBasisEquiv, underlyingClass_twistBasisEquiv,
    conjugateDual_class]
  exact dual_restrict_twist _ _ _ h _

theorem halfCharacter_action (w : weilSubgroup F E) :
    (artinNorm F E).halfCharacter (s.action w) = (artinNorm F E).halfCharacter w := by
  apply Units.ext
  change ((artinNorm F E).half (s.action w) : ℂ) = ((artinNorm F E).half w : ℂ)
  exact congrArg (fun x : ℝ => (Real.sqrt x : ℂ)) (s.artinNorm_action w)

theorem conjugateDual_halfTwist (k : ℤ) :
    s.conjugateDual (twistBasisEquiv ((artinNorm F E).halfCharacter ^ k) b) =
      twistBasisEquiv ((artinNorm F E).halfCharacter ^ (-k)) (s.conjugateDual b) := by
  apply s.conjugateDual_twist
  intro w
  let ev (x : weilSubgroup F E) : (weilSubgroup F E →ₜ* ℂˣ) →* ℂˣ :=
    { toFun := fun χ => χ x, map_one' := rfl, map_mul' := fun _ _ => rfl }
  change ev (s.action w⁻¹) ((artinNorm F E).halfCharacter ^ k) =
    ev w ((artinNorm F E).halfCharacter ^ (-k))
  rw [map_zpow, map_zpow]
  change ((artinNorm F E).halfCharacter (s.action w⁻¹)) ^ k =
    ((artinNorm F E).halfCharacter w) ^ (-k)
  rw [s.halfCharacter_action, map_inv, inv_zpow, zpow_neg]

/-- The Weil classes of the weights of a block of length `d`, in descending order. -/
def weilWeightString (hb : s.conjugateDual b = b) (d : ℕ) : Packet.WeightString s.conjugateDual d where
  entry j := twistBasisEquiv ((artinNorm F E).halfCharacter ^ ((d : ℤ) - 1 - 2 * j.val)) b
  reverse j := by
    rw [s.conjugateDual_halfTwist, hb]
    have he : -((d : ℤ) - 1 - 2 * j.val) = (d : ℤ) - 1 - 2 * j.rev.val := by
      rw [Fin.val_rev]; omega
    rw [he]

theorem weilWeightString_middle (hb : s.conjugateDual b = b) (d : ℕ) (hd : ¬Even d) :
    (s.weilWeightString b hb d).middle = {b} := by
  rw [Packet.WeightString.middle, dite_eq_right hd]
  have he : (d : ℤ) - 1 - 2 * (↑(d / 2) : ℤ) = 0 := by rw [Nat.even_iff] at hd; omega
  simp only [weilWeightString, he, zpow_zero, twistBasisEquiv_one, Equiv.refl_apply]

end QuadraticWeilLift
end Langlands.Endoscopy.Parameter
