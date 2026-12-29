import Langlands.Endoscopy.Weighted.UnramifiedRootOpposite
import Langlands.Endoscopy.Weighted.PairPositions

/-! # Unramified coroot points in the Galois defect -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Ngo Matrix
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable GeometricLie
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence GroupScheme.LocalSplitCell
open GroupScheme.LinkedRootParametrization GroupScheme.CocharacterUniformizer PinnedTransition
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie GeometricLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S}
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "M₀" => baseChanged F (inertiaFixedField F) C.M
local notation "M₁" => baseChanged F (SeparableClosure F) C.M
local notation "pin" => C.P.toSplitPinning

local notation "j₀" => _root_.CategoryTheory.Functor.map
  (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))) C.P.inclusion
local notation "T₀" => MonoidHom.range (rationalPoints.map (j₀))

namespace LocalLevi

variable (C) in
theorem geometric_torus_injective {x y : Points Ω C.P.torus.toGrp}
    (h : x ≫ C.P.inclusion.hom.hom = y ≫ C.P.inclusion.hom.hom) : x = y := by
  let : Mono (pin).inclusion.hom.hom := C.P.isMaximalTorus.2.1.mono_overHom
  obtain ⟨s, rfl⟩ := (overField Ω C.P.torus.toGrp).surjective x
  obtain ⟨t, rfl⟩ := (overField Ω C.P.torus.toGrp).surjective y
  rw [← overField_map, ← overField_map] at h
  exact congrArg (overField Ω C.P.torus.toGrp) ((cancel_mono (pin).inclusion.hom.hom).mp
    ((overField Ω C.M).injective h))

theorem unramified_torus_of_geometric {a : rationalPoints M₀} {x : Points Ω C.P.torus.toGrp}
    (h : towerPoint Ω C.M a = x ≫ C.P.inclusion.hom.hom) : a ∈ T₀ := by
  let : IsAffine C.P.torus.toGrp.X.left := isAffine_of_isAffineHom C.P.torus.toGrp.X.hom
  have hf (σ : Gal(Ω/F)) (hσ : σ ∈ separableInertia F) : σ • x = x := by
    have he : σ.restrictNormal (L) = 1 := by
      apply AlgEquiv.ext
      intro y
      exact (L).val.injective ((σ.restrictNormal_commutes (L) y).trans
        ((mem_inertiaFixedField_iff F _).mp y.property σ hσ))
    apply C.geometric_torus_injective
    have hc : (σ • x) ≫ C.P.inclusion.hom.hom = σ • (x ≫ C.P.inclusion.hom.hom) := by
      change GaloisPoint.conjugate F Ω _ σ x ≫ _ = GaloisPoint.conjugate F Ω _ σ _
      rw [GaloisPoint.conjugate, GaloisPoint.conjugate, affinePointMap_apply,
        affinePointMap_apply, Category.assoc]
    rw [hc, ← h, ← towerPoint_restrictNormal, he, rationalConjugate_one]
  obtain ⟨y, hy⟩ := exists_unramified_towerPoint hf
  refine ⟨y, towerPoint_injective (L) C.M ?_⟩
  rw [towerPoint_map, hy, h]

namespace ToralModel
variable (A : C.ToralModel) (r : KostantRootMaps C.P.toSplitPinning (fun _ => 1))
    {i : C.P.toSplitPinning.rootIndex}
    (N : KostantRootMaps.RootLift C.P.toSplitPinning A.fixedIntegral i)
local notation "d₀" => A.unramifiedDiag r N
local notation "K₀" => A.levi.baseChangeUnramified.integralPoints
local notation "B" => Lie.affineBaseChangeEquiv F (SeparableClosure F) C.M (SeparableClosure F)

theorem unramifiedDiag_torus (s : (L)ˣ) : d₀ s ∈ T₀ := by
  apply unramified_torus_of_geometric (x := overField Ω C.P.torus.toGrp
    ((pin).torusCocharacterPoint ((pin).rootDatum.coroot i) (Units.map (L).val.toMonoidHom s)))
  rw [unramifiedDiag_spec, N.binary_diag, SplitPinning.cocharacterPoint_eq_map]
  exact overField_map C.P.inclusion _

open private GeometricLie.overField_eq from Langlands.Endoscopy.Weighted.GeometricIntegralPoint

theorem unramifiedDiag_cartan (s : (L)ˣ) : towerPoint Ω C.M (d₀ s) =
    B (cartanCoroot pin i (Units.map (L).val.toMonoidHom s) ≫ (pin).inclusion.hom.hom) := by
  rw [unramifiedDiag_spec, N.binary_diag, SplitPinning.cocharacterPoint_eq_map,
    GeometricLie.overField_eq, cartanCoroot, Category.assoc]
  symm
  change Facet.CocharacterDescent.value (CommGroupScheme.groupHom ((pin).rootDatum.coroot i) ≫
    (pin).inclusion) (Units.map (L).val.toMonoidHom s) = _
  rw [Facet.CocharacterDescent.value_eq]
  apply Over.OverMorphism.ext
  rw [affineCocharacterValue_left, baseChangeCoeffEquiv_left, Grp.comp_hom_hom,
    Over.comp_left, ← Category.assoc]
  rfl

theorem unramifiedDiag_integral (s : (L)ˣ) (hs : ν (s.val : Ω) = 0) : d₀ s ∈ K₀ := by
  rw [← towerPoint_mem_modelPoints_iff, unramifiedDiag_cartan]
  exact A.coroot_mem i _ hs

/-- The diagonal factors as a multiplicative map over the inertia fixed field. -/
def unramifiedCoroot : (L)ˣ →* rationalPoints M₀ where
  toFun := d₀
  map_one' := by
    apply towerPoint_injective (L) C.M
    rw [unramifiedDiag_spec, N.binary_diag, map_one, map_one, map_one, map_one]
  map_mul' s t := by
    apply towerPoint_injective (L) C.M
    rw [map_mul, unramifiedDiag_spec, unramifiedDiag_spec, unramifiedDiag_spec,
      N.binary_diag, N.binary_diag, N.binary_diag, map_mul, map_mul, map_mul]

end ToralModel
end LocalLevi

namespace LocalLieFamily.PairPositions
open RationalLie
open scoped Classical
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {i : D.I} {Z : ToralPoint D (SeparableClosure F)}
    {A : C.ToralModel} (P : U.PairPositions A b Z i)
    (r : KostantRootMaps C.P.toSplitPinning (fun _ => 1))
    (N : KostantRootMaps.RootLift C.P.toSplitPinning A.fixedIntegral P.a)
    (hu : ∀ x, Z x ∈ inertiaFixedField F)
local notation "Δ" => (inertiaFixedField F) ≃ₐ[F] (inertiaFixedField F)

/-- The oriented exceptional value as a nonzero element of the inertia fixed field. -/
def rootUnit (hu : ∀ x, Z x ∈ inertiaFixedField F) : (L)ˣ :=
  Units.mk0 ⟨P.z.value P.a, by
    rcases P.exceptional.value with h | h
    · rw [h]; exact hu _
    · rw [h]; exact (L).neg_mem (hu _)⟩
    (fun h => (P.z.value P.a).ne_zero (congrArg (L).val h))

/-- The coroot factor on the coset exchanging the two values. -/
def positionFactor (hu : ∀ x, Z x ∈ inertiaFixedField F) (σ : Δ) : rationalPoints M₀ :=
  if σ (P.rootUnit hu).val = (P.rootUnit hu).val then 1 else
    A.unramifiedCoroot r N (P.rootUnit hu)

theorem positionFactor_torus (σ : Δ) : P.positionFactor r N hu σ ∈ T₀ := by
  rw [positionFactor]
  split
  · exact one_mem _
  · exact A.unramifiedDiag_torus r N _

theorem positionFactor_spec (σ : Gal(Ω/F)) :
    towerPoint Ω C.M (P.positionFactor r N hu (σ.restrictNormal (L))) =
      C.exceptionalFactor P.a (P.z.value P.a) σ := by
  have hs : Units.map (L).val.toMonoidHom (P.rootUnit hu) = P.z.value P.a := Units.ext rfl
  have he : σ.restrictNormal (L) (P.rootUnit hu).val = (P.rootUnit hu).val ↔
      σ (P.z.value P.a : Ω) = (P.z.value P.a : Ω) := by
    rw [← (L).val.injective.eq_iff]
    have hc := σ.restrictNormal_commutes (L) (P.rootUnit hu).val
    exact ⟨fun h => hc.symm.trans h, fun h => hc.trans h⟩
  rw [positionFactor, LocalLevi.exceptionalFactor, if_congr he rfl rfl]
  split
  · exact map_one _
  · exact (A.unramifiedDiag_cartan r N (P.rootUnit hu)).trans (by rw [hs])

/-- Remove the exceptional factor from the defect at the pinned diagonalizer. -/
def normalPart (hu : ∀ x, Z x ∈ inertiaFixedField F) (σ : Δ) : rationalPoints M₀ :=
  (P.positionFactor r N hu σ)⁻¹ * positionDefect P.g σ

theorem normalPart_mem (σ : Δ) :
    P.normalPart r N hu σ ∈ A.levi.baseChangeUnramified.integralPoints := by
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω σ
  change P.normalPart r N hu (τ.restrictNormal (L)) ∈ _
  rw [normalPart, positionDefect, ← towerPoint_mem_modelPoints_iff, map_mul, map_inv,
    P.positionFactor_spec, map_mul, map_inv, towerPoint_restrictNormal]
  exact P.defect τ

end LocalLieFamily.PairPositions
end Langlands.Endoscopy.Weighted
