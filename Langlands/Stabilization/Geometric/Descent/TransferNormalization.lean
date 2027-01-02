import Langlands.Stabilization.Geometric.Descent.TransferPhase
import Langlands.Stabilization.Geometric.Descent.TransferBaseChange

/-! # Normalizing a common relative transfer factor -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open Langlands.Galois Langlands.ProfiniteCohomology Langlands.GroupScheme
open Langlands.Endoscopy Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Geometric.Descent

open Elliptic Singular Parameter

variable {F : Type} [Field F] [NumberField F]
    {I G J : GroupScheme (Spec (CommRingCat.of F))}
    {hI : IsConnectedReductive I} {hG : IsConnectedReductive G} {i : I ⟶ G}

namespace Parameter.HasseData

variable (U : HasseData (D := J) hI hG i)

/-- Change the character convention simultaneously on the group, its
centralizer and the quotient torus. -/
def inverted : HasseData (D := J) hI hG i where
  derived := U.derived
  isDerived := U.isDerived
  simplyConnected := U.simplyConnected
  torus := U.torus
  isTorus := U.isTorus
  projection := U.projection
  isQuotient := U.isQuotient
  ambient := U.ambient.trans (Equiv.inv _)
  centralizer := U.centralizer.trans (Equiv.inv _)
  abelian := U.abelian.trans (Equiv.inv _)
  duality := by
    obtain ⟨f, g, t, h, k, l, u, v⟩ := U.duality
    refine ⟨f, g, t, ?_, ?_, ?_, ?_, ?_⟩
    · change (U.ambient NumberFieldHasseKernel.trivial)⁻¹ = 1
      rw [h, inv_one]
    · change (U.centralizer NumberFieldHasseKernel.trivial)⁻¹ = 1
      rw [k, inv_one]
    · change (U.abelian NumberFieldHasseKernel.trivial)⁻¹ = 1
      rw [l, inv_one]
    · intro a b
      simpa only [Equiv.trans_apply, Equiv.inv_apply, AddChar.inv_apply, map_neg] using u a (-b)
    · intro a b
      simpa only [Equiv.trans_apply, Equiv.inv_apply, AddChar.inv_apply, map_neg] using v a (-b)

theorem phase_inverted {y : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X}
    (hi : (G.pointCentralizer y).IsRepresentedBy i)
    [IsSeparated G.X.hom] [QuasiCompact G.X.hom] [Smooth I.X.hom] [GeometricallyConnected I.X.hom]
    (a : localKernel (dualCentreRep hI)) (c : AdelicallyConjugateClasses (F := F) y) :
    U.inverted.phase hi a c = (U.phase hi a c)⁻¹ :=
  AddChar.inv_apply' _ _

end Parameter.HasseData

namespace Transfer

variable {R : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Divide the relative factor by the Tate value of the base cochain. -/
def BaseCochain.normalize (b : BaseCochain R) (hR : IsTorus R.toGrp)
    (κ : fixedDual (geometricAction F R)) (r : ℂ) : ℂ :=
  r * (↑((tate hR b.muClass (component _ κ))⁻¹) : ℂ)

theorem BaseCochain.normalize_change (b c : BaseCochain R) (hR : IsTorus R.toGrp)
    (κ : fixedDual (geometricAction F R)) (r : ℂ) :
    c.normalize hR κ r = (tate hR (b.muClass * c.muClass⁻¹) (component _ κ) : ℂ) *
      b.normalize hR κ r := by
  rw [normalize, normalize, map_mul, map_inv, MonoidHom.mul_apply, MonoidHom.inv_apply,
    mul_left_comm, ← Units.val_mul, mul_right_comm, mul_inv_cancel, one_mul]

open Langlands.Global Elliptic.TorusShaGaloisNatural
open scoped TensorProduct

namespace PhasePresentation

variable {x : NumberFieldHasseKernel F I} {a : localKernel (dualCentreRep hI)}
    (P : PhasePresentation x a)

/-- The two cochains of the base points in a common torus presentation. -/
structure Comparison where
  H : GroupScheme (Spec (CommRingCat.of F))
  J : GroupScheme (Spec (CommRingCat.of F))
  j : P.R.toGrp ⟶ H
  injective : Function.Injective (pointMap j (AlgebraicClosure F ⊗[F] Adeles F))
  h : OverAdeles F H
  tw : Gal(AlgebraicClosure F/F) → Lie.AffinePoints H (AlgebraicClosure F)
  e : BaseChange P.L j h tw J
  b : BaseCochain P.R
  c : BaseCochain P.R
  first : b.Represents j h tw
  second : c.Represents j (h * e.ψ e.k) tw

namespace Comparison

variable {P} (E : P.Comparison)

def original (r : ℂ) : ℂ := E.b.normalize P.S.kernelTorus P.κ r

def changed (r : ℂ) : ℂ := E.c.normalize P.S.kernelTorus P.κ r

theorem changed_eq (r : ℂ) : E.changed r = (P.value : ℂ) * E.original r := by
  have := P.S.middleTorus.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := isAffine_of_isAffineHom P.T.toGrp.X.hom
  have := P.S.middleTorus.smooth
  rw [changed, E.b.normalize_change E.c, E.e.quotient E.injective E.first E.second]
  rfl

end Comparison
end PhasePresentation

variable {y : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X}
  (hi : (G.pointCentralizer y).IsRepresentedBy i)
  [IsSeparated G.X.hom] [QuasiCompact G.X.hom] [Smooth I.X.hom] [GeometricallyConnected I.X.hom]
  {D : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Phase comparison for a common relative factor, with the convention
`k⁻¹ σ(k)` for the correction in the covering torus. -/
theorem normalized_eq_phase (A : HasseFamily F) (hG : IsConnectedReductive G)
    (j : J ⟶ G) (hj : IsDerivedSubgroup j) (hJ : IsSimplyConnected J)
    (q : G ⟶ D.toGrp) (hD : IsTorus D.toGrp)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range j) q)
    {a : localKernel (dualCentreRep hI)} {c : AdelicallyConjugateClasses (F := F) y}
    {P : PhasePresentation (adelicallyConjugateClassesEquivRelativeHasseKernel hi c).val a}
    (E : P.Comparison) (r : ℂ) :
    E.changed r = (A.data hI hG i j hj hJ q hD hq).inverted.phase hi a c * E.original r := by
  rw [HasseData.phase_inverted, phase_eq hi A hG j hj hJ q hD hq P, inv_inv, E.changed_eq]

end Transfer
end Langlands.Stabilization.Geometric.Descent
