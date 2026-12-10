import Langlands.Global.SimilitudeNormMultiplierGeometry
import Langlands.Global.SimilitudeUnitaryKernel
import Langlands.Global.SpecialUnitarySplitting
import Langlands.GroupScheme.Reductive.AffineWeilConnectedReductive
import Langlands.GroupScheme.Reductive.ConnectedFibreLocusFibres

/-! # Geometric connectedness of rational norm-multiplier kernels -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.CentralSimple.UnitaryPoints
open scoped CategoryTheory.MonObj Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
  {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B)
  (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)

local notation "F" => σ.rationalFixedCenter
local notation "E" => RationalCenter B
local notation "τ" => σ.overRationalFixedCenter

local instance : FiniteDimensional F B :=
  Module.Finite.of_restrictScalars_finite ℚ F B

/-- The rational norm-multiplier kernel is the Weil restriction of the
special unitary group over the fixed center. -/
def rationalSpecialUnitaryGroupSchemeIso :
    σ.rationalSpecialUnitaryGroupScheme b hσ ≅
      AffineWeil.groupScheme ℚ F (UnitaryAlgebra.groupScheme E (asFirstKind τ)) := by
  let := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact restrictedNormMultiplierKernelIso b σ τ (fun _ => rfl) (σ.apply_center_eq_conjugation hσ)

/-- The twisted norm-multiplier kernel is the Weil restriction of the
special unitary group of the adjoint involution over the same fixed center. -/
def rationalTwistSpecialUnitaryGroupSchemeIso (a : Bˣ) (ha : σ (a : B) = a) :
    σ.rationalTwistSpecialUnitaryGroupScheme b hσ a ha ≅
      AffineWeil.groupScheme ℚ F
        (UnitaryAlgebra.groupScheme E (asFirstKind (σ.overRationalFixedCenter.adjoint a ha))) := by
  let := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact restrictedNormMultiplierKernelIso b (σ.hermitianTwist a ha)
    (σ.overRationalFixedCenter.adjoint a ha)
    (fun _ => rfl) (adjoint_apply_center τ a ha (σ.apply_center_eq_conjugation hσ))

/-- The rational special unitary kernel is connected reductive. -/
theorem rationalSpecialUnitaryGroupScheme_isConnectedReductive :
    IsConnectedReductive (σ.rationalSpecialUnitaryGroupScheme b hσ) := by
  let := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact IsConnectedReductive.of_iso (σ.rationalSpecialUnitaryGroupSchemeIso b hσ)
    (AffineWeil.isConnectedReductive_restriction ℚ F _
      (UnitaryAlgebra.isConnectedReductive_of_secondKind (asFirstKind τ)
        (σ.apply_center_eq_conjugation hσ)))

/-- The rational special unitary kernel of the hermitian twist is connected reductive. -/
theorem rationalTwistSpecialUnitaryGroupScheme_isConnectedReductive (a : Bˣ)
    (ha : σ (a : B) = a) :
    IsConnectedReductive (σ.rationalTwistSpecialUnitaryGroupScheme b hσ a ha) := by
  let := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact IsConnectedReductive.of_iso (σ.rationalTwistSpecialUnitaryGroupSchemeIso b hσ a ha)
    (AffineWeil.isConnectedReductive_restriction ℚ F _
      (UnitaryAlgebra.isConnectedReductive_of_secondKind
        (asFirstKind (σ.overRationalFixedCenter.adjoint a ha))
        (adjoint_apply_center τ a ha (σ.apply_center_eq_conjugation hσ))))

private theorem geometricallyConnected_of_reductive {G : GroupScheme (Spec (CommRingCat.of ℚ))}
    (hG : IsConnectedReductive G) : GeometricallyConnected G.X.hom := by
  let := hG.smooth
  let := hG.isAffineHom
  exact (ConnectedFibreLocus.geometricallyConnected_iff_connectedSpace G).mpr hG.connectedSpace

instance : GeometricallyConnected (σ.rationalSpecialUnitaryGroupScheme b hσ).X.hom :=
  geometricallyConnected_of_reductive (σ.rationalSpecialUnitaryGroupScheme_isConnectedReductive b hσ)

instance (a : Bˣ) (ha : σ (a : B) = a) :
    GeometricallyConnected (σ.rationalTwistSpecialUnitaryGroupScheme b hσ a ha).X.hom :=
  geometricallyConnected_of_reductive
    (σ.rationalTwistSpecialUnitaryGroupScheme_isConnectedReductive b hσ a ha)

end Langlands.Shimura.AlgebraInvolution
