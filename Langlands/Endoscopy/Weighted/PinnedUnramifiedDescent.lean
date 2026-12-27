import Langlands.Endoscopy.Weighted.PinnedUnitSteps
import Langlands.Endoscopy.Weighted.FiniteToralDiagonal
import Langlands.Endoscopy.Weighted.FacetHyperspecialSplit

/-! # Descent of the pinned diagonalizer and its Galois defects -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable GeometricLie
open UnramifiedUnitLangProof
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "L" => inertiaFixedField F
local notation "Ω" => SeparableClosure F
local notation "O" => extensionIntegers F (SeparableClosure F)

namespace GeometricLie
variable {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Inertia-fixed geometric points descend to the maximal unramified extension. -/
theorem exists_unramified_towerPoint [IsAffine G.X.left] {x : Points Ω G}
    (h : ∀ τ ∈ separableInertia F, τ • x = x) :
    ∃ g : rationalPoints (baseChanged F (L) G), towerPoint Ω G g = x := by
  have hd : DefinedOver (L) x := by
    intro a
    apply (mem_inertiaFixedField_iff F _).mpr
    intro τ hτ
    rw [← GaloisPoint.coordinates_conjugate]
    change GaloisPoint.coordinates F G Ω (τ • x) a = _
    rw [h τ hτ]
  obtain ⟨p, hp⟩ := exists_affinePointMap_eq_of_definedOver (L) hd
  refine ⟨(baseChangeCoeffEquiv F (L) G).symm p, ?_⟩
  rwa [towerPoint_val, MulEquiv.apply_symm_apply]

/-- Galois action on the geometric realization of an unramified point. -/
theorem towerPoint_restrictNormal [IsAffine G.X.left]
    (σ : Gal(Ω/F)) (g : rationalPoints (baseChanged F (L) G)) :
    towerPoint Ω G (rationalConjugate F (L) G (σ.restrictNormal (L)) g) =
      σ • towerPoint Ω G g := by
  rw [towerPoint_val, baseChangeCoeffEquiv_rationalConjugate, towerPoint_val]
  apply (GaloisPoint.coordinates F G Ω).injective
  apply AlgHom.ext
  intro a
  change _ = GaloisPoint.coordinates F G Ω (GaloisPoint.conjugate F Ω G σ _) a
  rw [coordinates_affinePointMap, GaloisPoint.coordinates_conjugate,
    GaloisPoint.coordinates_conjugate, coordinates_affinePointMap]
  exact σ.restrictNormal_commutes (L) _

attribute [local instance] Facet.splitNormedField Facet.splitUltrametric Facet.splitComplete
    Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

/-- Geometric points coming from the model over the integers of the separable closure. -/
def modelPoints (B : IntegralModel ↥𝒪[F] F G) : Subgroup (Points Ω G) :=
  (B.baseChange O Ω).coefficientIntegralPoints F Ω

private theorem integral_value (x : L) :
    (x : Ω) ∈ Set.range (algebraMap O Ω) ↔ IsIntegral ↥𝒪[F] x := by
  rw [Set.mem_range, ← Facet.integers_iff, ← mem_fixedFieldIntegers_iff_addValuation,
    ← IntegralModel.mem_range_fixedFieldIntegers_iff_isIntegral]
  exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩

/-- Membership of an unramified point in the model can be tested geometrically. -/
theorem towerPoint_mem_modelPoints_iff [IsAffine G.X.left] (B : IntegralModel ↥𝒪[F] F G)
    (g : rationalPoints (baseChanged F (L) G)) :
    towerPoint Ω G g ∈ modelPoints B ↔ g ∈ B.baseChangeUnramified.integralPoints := by
  have h := B.mem_baseChangeUnramified_integralPoints_iff (baseChangeCoeffEquiv F (L) G g)
  rw [MulEquiv.symm_apply_apply] at h
  rw [towerPoint_val, modelPoints, B.mem_baseChange_coefficientIntegralPoints_iff_genericCoordinates,
    h]
  refine forall_congr' fun a => ?_
  rw [G.affinePointEvaluation_map (CommAlgCat.ofHom (L).val) _ (B.genericCoordinate a)]
  exact integral_value _

/-- Integral geometric defects descend along with an inertia-fixed point. -/
theorem exists_unramified_integral_defects [IsAffine G.X.left]
    (B : IntegralModel ↥𝒪[F] F G) {x : Points Ω G}
    (h : ∀ τ ∈ separableInertia F, τ • x = x)
    (hd : ∀ σ : Gal(Ω/F), x * (σ • x)⁻¹ ∈ modelPoints B) :
    ∃ g : rationalPoints (baseChanged F (L) G), towerPoint Ω G g = x ∧
      ∀ σ : (L) ≃ₐ[F] (L), g * (rationalConjugate F (L) G σ g)⁻¹ ∈
        B.baseChangeUnramified.integralPoints := by
  obtain ⟨g, hg⟩ := exists_unramified_towerPoint h
  refine ⟨g, hg, fun σ => ?_⟩
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω σ
  change g * (rationalConjugate F (L) G (τ.restrictNormal (L)) g)⁻¹ ∈ _
  rw [← towerPoint_mem_modelPoints_iff, map_mul, map_inv, towerPoint_restrictNormal, hg]
  exact hd τ

end GeometricLie

namespace LocalLieFamily
variable {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    {b : RegularParameter π ρ S} {Z : ToralPoint D (SeparableClosure F)}
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

/-- For integral parameters with unit root values, integrality of the unit
steps suffices for an unramified pinned diagonalizer with integral defects. -/
theorem pinned_unramified (A : C.ToralModel) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hr : ∀ i ∈ S, ∀ j ∈ S, D.datum.reflectionPerm i j ∈ S)
    (hz : toralOrbit S Z = b.val) (hb : b.Integral)
    (hu : ∀ i ∈ S, ν (Z (D.datum.root i)) = 0) (hs : U.unitSteps ≤ modelPoints A.levi) :
    ∃ g : rationalPoints (baseChanged F (L) C.M), C.Diagonalizes (U.y b) Z (towerPoint Ω C.M g) ∧
      ∀ σ : (L) ≃ₐ[F] (L), g * (rationalConjugate F (L) C.M σ g)⁻¹ ∈
        A.levi.baseChangeUnramified.integralPoints := by
  obtain ⟨x, hx, hi, hd⟩ := U.pinned_diagonalizer hz hu
    (RegularParameter.unramified_of_unit_roots p hw hr hz hb hu)
  obtain ⟨g, hg, hg'⟩ := exists_unramified_integral_defects A.levi hi fun σ => hs (hd σ)
  exact ⟨g, hg.symm ▸ hx, hg'⟩

end LocalLieFamily
end Langlands.Endoscopy.Weighted
