import Langlands.Endoscopy.Weighted.PairCorootCocycle
import Langlands.Endoscopy.Weighted.ScalarChartPoints

/-! # Unramified transport for the nonsquare coroot class -/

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
open GroupScheme.TorusPointsTensorGalois Langlands.Ngo.Nonstandard LocalDuality Representation
open scoped Classical
namespace LocalLieFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {A : C.ToralModel} {Z : ToralPoint D (SeparableClosure F)}
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F
attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {i : D.I} (P : U.PairPositions A b Z i)
variable {P} {d : ℝ} {n : ℤ}
open TwistedConjugacy ClassFieldTheory.Local
local notation "M₀" => baseChanged F (inertiaFixedField F) C.M
local notation "α" => rationalConjugate F (inertiaFixedField F) C.M
local notation "φ" => positionFrobenius F
local notation "Fr" => pairFrobenius F
local notation "j₀" => _root_.CategoryTheory.Functor.map
  (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))) C.P.inclusion
local notation "T₀" => MonoidHom.range (rationalPoints.map (j₀))

namespace PairPositions
variable (P)

/-- Compare a transporter to the endpoint with the diagonalizers of the two points. -/
def transportPosition (c : LeviClasses (U.y b)) (t : rationalPoints M₀) : rationalPoints M₀ :=
  P.change c * t * P.g⁻¹

theorem transportPosition_mem {c : LeviClasses (U.y b)} {t : rationalPoints M₀}
    (ht : t • RationalLie.extend (L) (U.y b) = RationalLie.extend (L) (U.baseEndpoint b c)) :
    P.transportPosition c t ∈ T₀ := by
  rw [P.mem_torus_iff, transportPosition, target, mul_smul, inv_smul_smul, mul_smul, ht, P.same]

theorem transportPosition_defect (c : LeviClasses (U.y b)) (t : rationalPoints M₀) :
    (P.transportPosition c t)⁻¹ * positionDefect (P.change c) (φ) * α (φ) (P.transportPosition c t) =
      P.g * (t⁻¹ * α (φ) t) * P.g⁻¹ * positionDefect P.g (φ) := by
  rw [transportPosition, positionDefect, positionDefect, map_mul, map_mul, map_inv]
  group

namespace CentralizerChart
variable {P} (B : P.CentralizerChart)
local notation "Y" => GeometricLie.extend (SeparableClosure F) C.M (U.y b)

theorem adjust {c : LeviClasses (U.y b)}
    {z : Cocycle Gal(Ω/F) (Points Ω B.T.toGrp)}
    (hz : (classInvariant Ω C.M (U.y b) B.j B.hj (U.orbit b).A c).val = Quotient.mk _ z) :
    ∃ t : Points Ω C.M, t • (Y).val = (GeometricLie.extend Ω C.M (U.baseEndpoint b c)).val ∧
      ∀ σ : Gal(Ω/F), t⁻¹ * (σ • t) = z.val σ ≫ B.j.hom.hom := by
  let g := (U.orbit b).A.repr c
  let j := centralizerPoints Ω C.M (U.y b) B.j B.hj
  have hj (σ : Gal(Ω/F)) (a : Points Ω B.T.toGrp) : j (σ • a) = σ • j a := by
    apply (centralizerEquiv Ω C.M (U.y b) B.j B.hj).injective
    rw [centralizerEquiv_smul]
    change (centralizerEquiv Ω C.M (U.y b) B.j B.hj) ((centralizerEquiv Ω C.M (U.y b) B.j B.hj).symm _) =
      σ • (centralizerEquiv Ω C.M (U.y b) B.j B.hj) ((centralizerEquiv Ω C.M (U.y b) B.j B.hj).symm _)
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  rw [classInvariant_repr B.j B.hj _ c g ((U.orbit b).A.class_repr c)] at hz
  obtain ⟨a, ha⟩ := Quotient.exact hz
  refine ⟨g.val * (j a).val, ?_, fun σ => ?_⟩
  · rw [mul_smul, show (j a).val • (Y).val = (Y).val from (j a).property]
    exact (GeometricLie.extend_endpoint Ω C.M (U.y b) g).symm
  · have h := congrArg (fun x => (j x).val) (ha σ)
    rw [map_mul, map_mul, map_inv, hj, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv] at h
    have he : (j ((centralizerCocycle Ω C.M (U.y b) B.j B.hj g).val σ)).val =
        g.val⁻¹ * (σ • g.val) := centralizerCocycle_comp B.j B.hj g σ
    rw [he] at h
    change _ = (j (z.val σ)).val
    rw [h, smul_mul', mul_inv_rev]
    change _ = _ * (σ • (j a).val)
    group

theorem descend {c : LeviClasses (U.y b)}
    {z : Cocycle Gal(Ω/F) (Points Ω B.T.toGrp)}
    (hi : ∀ σ : separableInertia F, z.val σ.val = 1)
    (hz : (classInvariant Ω C.M (U.y b) B.j B.hj (U.orbit b).A c).val = Quotient.mk _ z) :
    ∃ t : rationalPoints M₀,
      t • RationalLie.extend (L) (U.y b) = RationalLie.extend (L) (U.baseEndpoint b c) ∧
      towerPoint Ω C.M (t⁻¹ * α (φ) t) = z.val (Fr) ≫ B.j.hom.hom := by
  obtain ⟨a, ha, he⟩ := B.adjust hz
  have hfix (σ : Gal(Ω/F)) (hσ : σ ∈ separableInertia F) : σ • a = a := by
    have h := he σ
    change a⁻¹ * (σ • a) = (centralizerPoints Ω C.M (U.y b) B.j B.hj (z.val σ)).val at h
    rw [show z.val σ = 1 from hi ⟨σ, hσ⟩, map_one, Subgroup.coe_one, inv_mul_eq_one] at h
    exact h.symm
  obtain ⟨t, ht⟩ := exists_unramified_towerPoint hfix
  refine ⟨t, ?_, ?_⟩
  · apply Lie.lieKernelMapLinear_base_injective (L) Ω M₀
    apply (Lie.kernelBaseChangeLinearEquiv F (L) C.M Ω).injective
    change Lie.kernelBaseChangeLinearEquiv F (L) C.M Ω
      (GeometricLie.extend Ω M₀ (t • RationalLie.extend (L) (U.y b))).val =
      Lie.kernelBaseChangeLinearEquiv F (L) C.M Ω
      (GeometricLie.extend Ω M₀ (RationalLie.extend (L) (U.baseEndpoint b c))).val
    rw [towerPoint_smul, ht, ha]
    simpa only [one_smul, map_one] using
      (towerPoint_smul (E := (L)) (K := Ω) (G := C.M) 1 (U.baseEndpoint b c)).symm
  · rw [map_mul, map_inv, ← pairFrobenius_restrict, towerPoint_restrictNormal, ht, he]

end CentralizerChart
end PairPositions
end LocalLieFamily
end Langlands.Endoscopy.Weighted
