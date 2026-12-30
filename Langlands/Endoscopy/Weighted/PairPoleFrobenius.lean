import Langlands.Endoscopy.Weighted.PairPoleOrbitCount
import Langlands.Galois.Local.SeparableUnramifiedFrobenius

/-! # Testing fixed pole positions by arithmetic Frobenius -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MulAction Ngo
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable LocalModel
open GeometricLie PrimeDescent RationalLie SimultaneousTransfer StableOrbit
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 14000
open Langlands.AlgebraicGeometry.PointTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "L" => inertiaFixedField F
local notation "Δ" => (inertiaFixedField F) ≃ₐ[F] (inertiaFixedField F)

/-- Arithmetic Frobenius on the inertia fixed field used to test integral cosets. -/
def positionFrobenius (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : inertiaFixedField F ≃ₐ[F] inertiaFixedField F :=
  (exists_fixedField_arithmeticFrobenius F).choose

private theorem approx_finite (E : IntermediateField F (inertiaFixedField F))
    [FiniteDimensional F E] (σ : Δ) : ∃ n : ℤ, ∀ x ∈ E, (positionFrobenius F ^ n) x = σ x := by
  obtain ⟨n, hn⟩ := (exists_fixedField_arithmeticFrobenius F).choose_spec.1 E inferInstance σ
  refine ⟨n, fun x hx => ?_⟩
  have hh := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hn x hx
  rw [AlgEquiv.mul_apply] at hh
  have he := congrArg σ hh
  rwa [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at he

theorem positionFrobenius_fixed_iff (x : L) :
    positionFrobenius F x = x ↔ ∀ σ : Δ, σ x = x := by
  refine ⟨fun h σ => ?_, fun h => h _⟩
  let E := IntermediateField.adjoin F ({x} : Set (L))
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin
    fun y _ => Algebra.IsSeparable.isIntegral F y
  obtain ⟨n, hn⟩ := approx_finite E σ
  rw [← hn x (IntermediateField.subset_adjoin _ _ (Set.mem_singleton x))]
  exact (stabilizer (Δ) x).zpow_mem (mem_stabilizer_iff.mpr h) n

namespace RationalLie
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (M : IntegralModel ↥𝒪[F] F G)
local notation "H" => rationalPoints (baseChanged F (inertiaFixedField F) G)
local notation "α" => rationalConjugate F (inertiaFixedField F) G
local notation "K₀" => M.baseChangeUnramified.integralPoints

private theorem approx_point (x : H) (σ : Δ) :
    ∃ n : ℤ, α (positionFrobenius F ^ n) x = α σ x := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨E, hfin, -, hE, y, hy⟩ := GaloisPoint.exists_finiteUnramified_definition G
    (baseChangeCoeffEquiv F (L) G x)
  have : FiniteDimensional F (IntermediateField.restrict hE) :=
    LinearEquiv.finiteDimensional (IntermediateField.restrictAlgEquiv hE).toLinearEquiv
  obtain ⟨n, hn⟩ := approx_finite (IntermediateField.restrict hE) σ
  refine ⟨n, (baseChangeCoeffEquiv F (L) G).injective ?_⟩
  rw [baseChangeCoeffEquiv_rationalConjugate, baseChangeCoeffEquiv_rationalConjugate, ← hy]
  apply (GaloisPoint.coordinates F G (L)).injective
  apply AlgHom.ext
  intro a
  rw [GaloisPoint.coordinates_conjugate, GaloisPoint.coordinates_conjugate]
  apply hn
  rw [GaloisPoint.coordinates_apply, G.affinePointEvaluation_map]
  exact (IntermediateField.mem_restrict hE _).mpr
    (G.affinePointEvaluation (CommAlgCat.of F E) y a).property

theorem coset_frobenius_iff (x : H) :
    x⁻¹ * α (positionFrobenius F) x ∈ K₀ ↔ ∀ σ : Δ, x⁻¹ * α σ x ∈ K₀ := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let J : Subgroup (Δ) := {
    carrier := {σ | x⁻¹ * α σ x ∈ K₀}
    one_mem' := by
      change x⁻¹ * α 1 x ∈ K₀
      rw [rationalConjugate_one, inv_mul_cancel]
      exact (K₀).one_mem
    mul_mem' := by
      intro σ τ hs ht
      have e := (M.mem_baseChangeUnramified_integralPoints_rationalConjugate_iff σ
        (x⁻¹ * α τ x)).mpr ht
      rw [map_mul, map_inv, ← rationalConjugate_mul] at e
      exact LocalLieFamily.PairPositions.coset_trans (x := x) (y := α σ x) hs e
    inv_mem' := by
      intro σ hs
      have e := (M.mem_baseChangeUnramified_integralPoints_rationalConjugate_iff σ⁻¹
        (x⁻¹ * α σ x)).mpr hs
      rw [map_mul, map_inv, ← rationalConjugate_mul, inv_mul_cancel, rationalConjugate_one] at e
      exact LocalLieFamily.PairPositions.coset_symm e }
  refine ⟨fun h σ => ?_, fun h => h _⟩
  obtain ⟨n, hn⟩ := approx_point x σ
  rw [← hn]
  exact J.zpow_mem (show positionFrobenius F ∈ J from h) n

theorem position_frobenius_iff (d w : H) :
    w⁻¹ * positionDefect d (positionFrobenius F) * α (positionFrobenius F) w ∈ K₀ ↔
    ∀ σ : Δ, w⁻¹ * positionDefect d σ * α σ w ∈ K₀ := by
  simpa only [positionDefect, mul_inv_rev, inv_inv, map_mul, map_inv, mul_assoc] using
    coset_frobenius_iff M (d⁻¹ * w)

end RationalLie

namespace LocalLieFamily.PairPositions
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {A : C.ToralModel} {Z : ToralPoint D (SeparableClosure F)}
local notation "M₀" => baseChanged F (inertiaFixedField F) C.M
local notation "j₀" => _root_.CategoryTheory.Functor.map
  (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))) C.P.inclusion
local notation "T₀" => MonoidHom.range (rationalPoints.map (j₀))
local notation "K₀" => A.levi.baseChangeUnramified.integralPoints
local notation "G₀" => rationalPoints (M₀)
local notation "Δ" => (inertiaFixedField F) ≃ₐ[F] (inertiaFixedField F)
local notation "α" => rationalConjugate F (inertiaFixedField F) C.M

attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {i : D.I} (P : U.PairPositions A b Z i)

namespace PoleCoordinates
variable {P} (D₀ : P.PoleCoordinates)

theorem fixedPoles_iff (s : PoleParameter F) : s ∈ D₀.fixedPoles ↔
    (D₀.lower s)⁻¹ * positionDefect P.g (positionFrobenius F) *
      α (positionFrobenius F) (D₀.lower s) ∈ K₀ := by
  change D₀.lower s ∈ P.positions (U.distinguished b) ↔ _
  have he := D₀.lower_mem_iff (U.distinguished b) (T₀).one_mem s
  simp only [one_mul, P.origin] at he
  exact he.trans (position_frobenius_iff A.levi P.g _).symm

end PoleCoordinates
end LocalLieFamily.PairPositions
end Langlands.Endoscopy.Weighted
