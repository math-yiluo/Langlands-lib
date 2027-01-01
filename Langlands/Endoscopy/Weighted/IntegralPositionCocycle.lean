import Langlands.Endoscopy.Weighted.UnramifiedIntegralOrbit
import Langlands.GroupScheme.GaloisCocycleTowerRecovery
import Langlands.GroupScheme.UnramifiedIntegralCosetDescent

/-! # Integral position defects in the unramified centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open Nonstandard SimultaneousTransfer StableOrbit RationalLie GeometricLie
open GroupScheme.GaloisPointComparison LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie ENNReal
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000


variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "L" => inertiaFixedField F

namespace RationalLie
variable {G H : GroupScheme (Spec (CommRingCat.of F))}
local notation "G₀" => baseChanged F (L) G
local notation "BG" => GroupScheme.baseChange (baseMap F (L))

/-- A cocycle on the maximal unramified extension with trivial restriction to
the subgroup fixing some finite unramified Galois field. -/
structure IsPositionCocycle (z : Gal((L)/F) → rationalPoints G₀) : Prop where
  law : ∀ σ τ, z (σ * τ) = z σ * rationalConjugate F (L) G σ (z τ)
  finite : ∃ (E : IntermediateField F (SeparableClosure F)) (_ : FiniteDimensional F E)
      (_ : IsGalois F E) (hE : E ≤ L),
    let : Algebra E (L) := (IntermediateField.inclusion hE).toAlgebra
    let : IsScalarTower F E (L) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∀ σ : Gal((L)/F), σ.restrictNormal E = 1 → z σ = 1

namespace IsPositionCocycle
variable {z : Gal((inertiaFixedField F)/F) →
    rationalPoints (GaloisPointComparison.baseChanged F (inertiaFixedField F) G)}

theorem map (hz : IsPositionCocycle z) (j : G ⟶ H) :
    IsPositionCocycle (fun σ => rationalPoints.map ((BG).map j) (z σ)) := by
  refine ⟨fun σ τ => ?_, ?_⟩
  · rw [hz.law, map_mul, TensorTorusPoints.rationalConjugate_map]
  · obtain ⟨E, hfin, hgal, hE, he⟩ := hz.finite
    exact ⟨E, hfin, hgal, hE, fun σ hσ => by rw [he σ hσ, map_one]⟩

theorem of_map (j : G ⟶ H) (hj : Function.Injective (rationalPoints.map ((BG).map j)))
    (hz : IsPositionCocycle (fun σ => rationalPoints.map ((BG).map j) (z σ))) :
    IsPositionCocycle z := by
  refine ⟨fun σ τ => hj ?_, ?_⟩
  · rw [map_mul, ← TensorTorusPoints.rationalConjugate_map]
    exact hz.law σ τ
  · obtain ⟨E, hfin, hgal, hE, he⟩ := hz.finite
    exact ⟨E, hfin, hgal, hE, fun σ hσ => hj ((he σ hσ).trans (map_one _).symm)⟩

theorem defect [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (d : rationalPoints G₀) :
    IsPositionCocycle (positionDefect d) := by
  refine ⟨fun σ τ => ?_, ?_⟩
  · simp only [positionDefect, rationalConjugate_mul, map_mul, map_inv]
    group
  · let b := baseChangeCoeffEquiv F (L) G
    obtain ⟨E, hfin, hgal, hE, x, hx⟩ := GaloisPoint.exists_finiteUnramified_definition G (b d)
    let : Algebra E (L) := (IntermediateField.inclusion hE).toAlgebra
    let : IsScalarTower F E (L) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have he : GaloisPoint.relativeExtend F E (L) G x = b d := hx
    refine ⟨E, hfin, hgal, hE, fun σ hσ => ?_⟩
    have hfix : rationalConjugate F (L) G σ d = d := by
      apply b.injective
      rw [baseChangeCoeffEquiv_rationalConjugate, ← he,
        ← GaloisPoint.relativeExtend_conjugate, hσ, GaloisPoint.conjugate_one]
    rw [positionDefect, hfix, mul_inv_cancel]

/-- A cocycle in the integral subgroup of a reductive model is the defect of a unit. -/
theorem integral_boundary [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (hz : IsPositionCocycle z) (M : IntegralModel ↥𝒪[F] F G) (hM : IsReductive M.group)
    (hu : ∀ σ, z σ ∈ M.baseChangeUnramified.integralPoints) :
    ∃ d ∈ M.baseChangeUnramified.integralPoints, ∀ σ, positionDefect d σ = z σ := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨E, hfin, hgal, hE, he⟩ := hz.finite
  let : Algebra E (L) := (IntermediateField.inclusion hE).toAlgebra
  let : IsScalarTower F E (L) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let c (σ : Gal((L)/F)) := baseChangeCoeffEquiv F (L) G (z σ)
  have hc (σ τ) : c (σ * τ) = c σ * GaloisPoint.conjugate F (L) G σ (c τ) := by
    unfold c
    rw [hz.law, map_mul, baseChangeCoeffEquiv_rationalConjugate]
  have ht (σ : Gal((L)/F)) (hσ : σ.restrictNormal E = 1) : c σ = 1 := by
    unfold c
    rw [he σ hσ, map_one]
  let a := GaloisCocycleTowerRecovery.value F E (L) G c hc ht
  have ha (σ : Gal((L)/F)) : GaloisPoint.relativeExtend F E (L) G (a (σ.restrictNormal E)) = c σ :=
    GaloisCocycleTowerRecovery.extend_value F E (L) G c hc ht σ
  have hint (σ : Gal(E/F)) : M.HasIntegralCoordinates E (a σ) := by
    apply IntegralModel.hasIntegralCoordinates_of_relativeExtend M («L» := L)
    have hr : GaloisPoint.relativeExtend F E (L) G (a σ) = c (σ.liftNormal (L)) := by
      simpa only [AlgEquiv.restrict_liftNormal] using ha (σ.liftNormal (L))
    rw [hr, ← M.mem_baseChangeUnramified_integralPoints_iff]
    unfold c
    rw [MulEquiv.symm_apply_apply]
    exact hu _
  obtain ⟨f, hf, hcf⟩ := localUnramifiedIntegralCocycleVanishing F G M hM.smooth
    (UnramifiedUnitLangProof.connectedSpace_specialFibre M hM) E hE a
    (GaloisCocycleTowerRecovery.value_mul F E (L) G c hc ht) hint
  let u := GaloisPoint.relativeExtend F E (L) G f
  refine ⟨(baseChangeCoeffEquiv F (L) G).symm u,
    (M.mem_baseChangeUnramified_integralPoints_iff u).mpr ?_, fun σ => ?_⟩
  · intro r
    have hi := hf r
    rw [← GaloisPoint.coordinates_apply] at hi ⊢
    unfold u
    rw [GaloisPoint.coordinates_relativeExtend]
    exact hi.map ((IsScalarTower.toAlgHom F E (L)).restrictScalars 𝒪[F])
  · apply (baseChangeCoeffEquiv F (L) G).injective
    rw [positionDefect, map_mul, map_inv, baseChangeCoeffEquiv_rationalConjugate,
      MulEquiv.apply_symm_apply]
    change u * (GaloisPoint.conjugate F (L) G σ u)⁻¹ = c σ
    rw [← ha σ, hcf, map_mul, map_inv, GaloisPoint.relativeExtend_conjugate]

end IsPositionCocycle

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {M : IntegralModel ↥𝒪[F] F G}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    {x y : Space G} (j : T.toGrp ⟶ G) (hj : (Lie.elementCentralizer G y.toMul).IsRepresentedBy j)

include hj in
/-- Lift the integral defect of a transporter to a cocycle in the torus units. -/
theorem IntegralTransport.lift_defect {d : rationalPoints G₀} (hd : IntegralTransport M y x d) :
    ∃ z : Gal((L)/F) → rationalPoints (baseChanged F (L) T.toGrp), IsPositionCocycle z ∧
      (∀ σ, z σ ∈ torusUnits j M) ∧ ∀ σ, rationalPoints.map ((BG).map j) (z σ) = positionDefect d σ := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hs (σ) : positionDefect d σ ∈ (rationalPoints.map ((BG).map j)).range := by
    rw [← unramified_stabilizer j hj]
    exact hd.stabilizes σ
  choose z hz using hs
  refine ⟨z, IsPositionCocycle.of_map j ?_ ?_, fun σ => ?_, hz⟩
  · have hr := Lie.elementCentralizer_isRepresentedBy_baseChange (K := L) y.toMul j hj
    let _ := hr.1
    intro a b h
    exact (cancel_mono ((BG).map j).hom.hom).mp h
  · rw [show (fun σ => rationalPoints.map ((BG).map j) (z σ)) = positionDefect d from funext hz]
    exact IsPositionCocycle.defect d
  · rw [torusUnits, Subgroup.mem_comap, hz]
    exact hd.defect σ

end RationalLie
end Langlands.Endoscopy.Weighted
