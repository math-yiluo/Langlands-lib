import Langlands.GroupScheme.FppfTorsor
import Langlands.GroupScheme.FieldPoints
import Langlands.GroupScheme.IntegralTorsorPoint
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Torus.NormCriterionCocycleTrivialization
import Langlands.AlgebraicGeometry.SmoothFiniteGaloisPoint
import Langlands.FieldTheory.HenselianDiscreteDimensionLEOneProof
import Langlands.CommutativeAlgebra.FiniteLocalHenselianProof
import Langlands.CommutativeAlgebra.HenselianSimpleRoots
import Langlands.LocalField.LaurentSeries

/-! # Sections of torus torsors on a geometric punctured disc -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open Langlands.GroupScheme Langlands.FieldTheory
open scoped WithZero

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

/-- Obtain a point over a finite Galois extension and descend the corrected
point using the torus cocycle on that same cover. -/
theorem torusTorsor_section (K : Type u) [Field K] (hK : HasDimensionLEOne K)
    {T : GroupScheme (Spec (CommRingCat.of K))} (hT : IsTorus T) (P : FppfTorsor T) :
    Nonempty (𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ P.X) := by
  have h := hT.isConnectedReductive_of_fieldSplitting
  have := h.isAffineHom
  have := h.smooth
  have := P.affine
  have : IsAffine P.X.left := isAffine_of_isAffineHom P.X.hom
  have : Smooth P.X.hom := IntegralTorsorPoint.smooth_of_isIso_leftSMul T P.X P.flat
    P.surjective inferInstance P.isIso_leftSMul
  have : Nonempty P.X.left := by
    obtain ⟨x, _⟩ := P.surjective.surj (Classical.choice inferInstance)
    exact ⟨x⟩
  obtain ⟨L, _, _, _, _, σ, hσ⟩ :=
    Langlands.AlgebraicGeometry.exists_finiteGalois_point_of_smooth K P.X.hom
  let p : GaloisCocycle.cover K L ⟶ P.X := Over.homMk σ hσ
  have : EffectiveEpi (GaloisCocycle.cover K L).hom := FieldPoints.effectiveEpi_specMap K L
  obtain ⟨s, hs⟩ := exists_section_of_isTrivial P.isIso_leftSMul p
    (hT.cocycle_isTrivial_of_dimensionLEOne K L T hK _)
  exact ⟨Over.homMk s hs⟩

/-- The Laurent series field over an algebraically closed field satisfies the
finite separable norm criterion. -/
theorem laurentDimensionLEOne (k : Type u) [Field k] [IsAlgClosed k] :
    HasDimensionLEOne (LaurentSeries k) := by
  let v := (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰)
  let e : PowerSeries k ≃+* v.valuationSubring := LocalField.Laurent.powerSeriesEquivValuedIntegers k
  let _ : Algebra (PowerSeries k) v.valuationSubring := e.toRingHom.toAlgebra
  have : Module.Finite (PowerSeries k) v.valuationSubring :=
    Module.Finite.of_surjective (Algebra.linearMap (PowerSeries k) v.valuationSubring) e.surjective
  have hR := CommutativeAlgebra.finiteLocalHenselian (PowerSeries k) v.valuationSubring
  have hκ : IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring) :=
    IsAlgClosed.of_ringEquiv k _ (LocalField.Laurent.valuedResidueEquiv k).symm
  exact henselianDiscreteDimensionLEOne _ v (LaurentSeries.valuation_surjective k) hR hκ

/-- A choice of section on a puncture with algebraically closed coefficients.
No compatibility between the choices on different punctures is needed. -/
def punctureSection (k : Type u) [Field k] [IsAlgClosed k]
    {T : GroupScheme (Spec (CommRingCat.of (LaurentSeries k)))}
    (hT : IsTorus T) (P : FppfTorsor T) :
    𝟙_ (Over (Spec (CommRingCat.of (LaurentSeries k)))) ⟶ P.X :=
  (torusTorsor_section _ (laurentDimensionLEOne k) hT P).some

end Langlands.Ngo.Hitchin.DiscProduct
