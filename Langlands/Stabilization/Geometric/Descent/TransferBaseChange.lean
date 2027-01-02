import Langlands.Stabilization.Geometric.Descent.TransferBoundary
import Langlands.Stabilization.Elliptic.AdelicTorusAssembly

/-! # Changing the base point in the adelic transfer cocycle -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open Langlands.Endoscopy Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj Classical TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace Langlands.Stabilization.Geometric.Descent.Transfer

open Elliptic Elliptic.TorusShaGaloisNatural
open GroupScheme.NumberFieldHasseKernel

variable {F : Type} [Field F] [NumberField F]
  {R T D : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : R ⟶ T} {p : T ⟶ D}
  {H J : GroupScheme (Spec (CommRingCat.of F))}

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "B" => (AlgebraicClosure F ⊗[F] Adeles F)

abbrev act (H : GroupScheme (Spec (CommRingCat.of F))) (σ : Γ) :
    OverAdeles F H →* OverAdeles F H :=
  TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) H σ

/-- A function on the absolute Galois group which becomes a continuous
cocycle after dividing by diagonal points. -/
structure BaseCochain (R : CommGroupScheme (Spec (CommRingCat.of F))) where
  v : Γ → OverAdeles F R.toGrp
  z : TwistedConjugacy.Cocycle Γ (TorusAdeleQuotient F R)
  continuous : IsLocallyConstant z.val
  project : ∀ σ, z.val σ = QuotientGroup.mk' (geometricDiagonal F R.toGrp).range (v σ)

namespace BaseCochain

variable (b : BaseCochain R)

def muClass : TorusAdeleH1 F R := lcClass b.z b.continuous

/-- The formula for the cochain with conjugating element `h` and
geometric lifts `u` of the inner twist. -/
def Represents (j : R.toGrp ⟶ H) (h : OverAdeles F H) (u : Γ → GeometricPoints H) : Prop :=
  ∀ σ, pointMap j B (b.v σ) = h * geometricDiagonal F H (u σ) * (act H σ h)⁻¹

end BaseCochain

/-- The point `k` and the identification of its torus with the kernel
of the covering torus sequence. The input uses `k⁻¹ σ(k)`. -/
structure BaseChange (L : TorusLift i p) (j : R.toGrp ⟶ H)
    (h : OverAdeles F H) (u : Γ → GeometricPoints H) (J : GroupScheme (Spec (CommRingCat.of F))) where
  ψ : OverAdeles F J ≃* OverAdeles F H
  twist : ∀ σ y, ψ (act J σ y) = geometricDiagonal F H (u σ) * act H σ (ψ y) *
    (geometricDiagonal F H (u σ))⁻¹
  k : OverAdeles F J
  embed : OverAdeles F R.toGrp →* OverAdeles F J
  align : ∀ r, pointMap j B r = (h * ψ k) * ψ (embed r) * (h * ψ k)⁻¹
  lift : ∀ σ, ∃ r, embed r = k⁻¹ * act J σ k ∧ adeleMap i r = L.correction σ

namespace BaseChange

variable {L : TorusLift i p} {j : R.toGrp ⟶ H} {h : OverAdeles F H}
  {tw : Gal(AlgebraicClosure F/F) → Lie.AffinePoints H (AlgebraicClosure F)}
  (e : BaseChange L j h tw J)

/-- Image of the correction in the original simply connected group. -/
theorem embed_w (σ : Γ) : e.embed (L.w σ) = e.k⁻¹ * act J σ e.k := by
  obtain ⟨r, hr, hq⟩ := e.lift σ
  rw [L.injective ((L.image σ).trans hq.symm), hr]

private theorem change_identity {M : Type} [Group M] (h k u a b : M) :
    ((h * k) * (k⁻¹ * (u * b * u⁻¹)) * (h * k)⁻¹) * ((h * k) * u * (a * b)⁻¹) =
      h * u * a⁻¹ := by group

/-- The new cochain is the old one divided by the correction. -/
theorem compare {b c : BaseCochain R} (hj : Function.Injective (pointMap j B))
    (hb : b.Represents j h tw) (hc : c.Represents j (h * e.ψ e.k) tw) (σ : Γ) :
    b.v σ = L.w σ * c.v σ := by
  apply hj
  rw [map_mul, hb, hc, e.align (L.w σ), e.embed_w, map_mul e.ψ, map_inv e.ψ, e.twist,
    map_mul (act H σ)]
  exact (change_identity _ _ _ _ _).symm

variable [IsAffine T.toGrp.X.left] [LocallyOfFiniteType T.toGrp.X.hom]

theorem quotient {b c : BaseCochain R} (hj : Function.Injective (pointMap j B))
    (hb : b.Represents j h tw) (hc : c.Represents j (h * e.ψ e.k) tw) :
    b.muClass * c.muClass⁻¹ = L.ν := by
  suffices b.muClass = L.ν * c.muClass by rw [this, mul_inv_cancel_right]
  apply TorusTransfer.lcClass_mul
  intro σ
  rw [b.project, c.project, e.compare hj hb hc, map_mul]
  rfl

end BaseChange
end Langlands.Stabilization.Geometric.Descent.Transfer
