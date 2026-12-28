import Langlands.Endoscopy.Weighted.UnramifiedRootLift
import Langlands.Endoscopy.Weighted.UnramifiedCoordinates
import Langlands.GroupScheme.FieldPoints
import Langlands.GroupScheme.IntegralModel.TowerPoints

/-! # Root coordinates at intermediate fields of the separable closure -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Geometry.Building SplitIntegralPinning GeometricLie PrimeDescent UnramifiedUnitLangProof
open LocalGalois LocalGalois.Separable Facet GroupScheme.GaloisPointComparison
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 14000

attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "Ω" => SeparableClosure F

namespace GeometricLie
variable {G : GroupScheme (Spec (CommRingCat.of F))}
    {E : IntermediateField F (SeparableClosure F)}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem towerPoint_injective (E : IntermediateField F Ω) (G : GroupScheme (Spec (CommRingCat.of F))) :
    Function.Injective (towerPoint (E := E) Ω G) :=
  (FieldPoints.affineMap_injective G).comp (overField E G).injective

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem exists_towerPoint_of_fixed [IsAffine G.X.left] {x : Points Ω G}
    (h : ∀ σ ∈ E.fixingSubgroup, σ • x = x) :
    ∃ g : rationalPoints (baseChanged F E G), towerPoint Ω G g = x := by
  have hd : DefinedOver E x := by
    intro a
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    rw [← GaloisPoint.coordinates_conjugate]
    change GaloisPoint.coordinates F G Ω (σ • x) a = _
    rw [h σ hσ]
  obtain ⟨p, hp⟩ := exists_affinePointMap_eq_of_definedOver E hd
  refine ⟨(baseChangeCoeffEquiv F E G).symm p, ?_⟩
  rwa [towerPoint_val, MulEquiv.apply_symm_apply]

theorem towerPoint_stage_integral_iff [IsAffine G.X.left] (M : IntegralModel ↥𝒪[F] F G)
    (Q : UnramifiedStage F) (g : rationalPoints (baseChanged F Q.K G)) :
    towerPoint Ω G g ∈ modelPoints M ↔ g ∈ (M.baseChangeValued Q.K).integralPoints := by
  rw [towerPoint_val, modelPoints, M.mem_baseChange_coefficientIntegralPoints_iff_genericCoordinates,
    M.mem_baseChangeValued_iff_evaluation]
  refine forall_congr' fun a => ?_
  rw [G.affinePointEvaluation_map (CommAlgCat.ofHom Q.K.val) _ (M.genericCoordinate a),
    Set.mem_range, ← Facet.integers_iff]
  suffices ∀ x : Q.K, 0 ≤ LocalField.algebraicExtensionAddValuation F Ω (x : Ω) ↔
      x ∈ Set.range (algebraMap ↥𝒪[Q.K] Q.K) by exact this _
  intro x
  rw [Q.integral_iff]
  exact ⟨fun hz => ⟨⟨_, hz⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.property⟩

theorem overField_mem_modelPoints_iff (M : IntegralModel ↥𝒪[F] F G)
    (g : rationalPoints (baseChanged F Ω G)) :
    overField Ω G g ∈ modelPoints M ↔
      g ∈ (M.baseChange (extensionIntegers F Ω) Ω).integralPoints := by
  have he : overField Ω G g = baseChangeCoeffEquiv F Ω G g := by
    change Lie.affineBaseChangeEquiv F Ω G Ω (AffineWeil.sectionsCoeffEquiv Ω _ g) = _
    apply Over.OverMorphism.ext
    rw [Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left, baseChangeCoeffEquiv_left]
  rw [he, modelPoints, IntegralModel.mem_coefficientIntegralPoints_iff, MulEquiv.symm_apply_apply]

end GeometricLie

variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S}

theorem PrimeDescent.UnramifiedStage.Covers.fixing_le {Q : UnramifiedStage F} (h : Q.Covers π) :
    Q.K.fixingSubgroup ≤ π.proj.ker := by
  let H : ClosedSubgroup Gal(Ω/F) := ⟨π.proj.ker, π.proj.ker.isClosed_of_isOpen π.open_ker⟩
  have he : (IntermediateField.fixedField π.proj.ker).fixingSubgroup = π.proj.ker :=
    InfiniteGalois.fixingSubgroup_fixedField H
  exact (IntermediateField.fixingSubgroup_le h).trans he.le

namespace LocalLevi.ToralModel
variable (A : C.ToralModel) (r : KostantRootMaps C.P.toSplitPinning (fun _ => 1))
    {i : C.P.toSplitPinning.rootIndex}
    (N : KostantRootMaps.RootLift C.P.toSplitPinning A.fixedIntegral i)
    {E : IntermediateField F (SeparableClosure F)} (hE : E.fixingSubgroup ≤ π.proj.ker)

include hE in
private theorem upper_exists (s : E) :
    ∃ g : rationalPoints (baseChanged F E C.M),
      towerPoint Ω C.M g = overField Ω C.M (fieldRootPoint (N.upperMap r) (s : Ω)) := by
  apply exists_towerPoint_of_fixed
  intro σ hσ
  rw [A.upper_transport r N (hE hσ),
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ s s.property]

/-- Upper root coordinate at a field over which the pinned quotient is trivial. -/
def upperAt (s : E) : rationalPoints (baseChanged F E C.M) :=
  (A.upper_exists r N hE s).choose

theorem upperAt_spec (s : E) :
    towerPoint Ω C.M (A.upperAt r N hE s) =
      overField Ω C.M (fieldRootPoint (N.upperMap r) (s : Ω)) :=
  (A.upper_exists r N hE s).choose_spec

theorem upperAt_sub (s t : E) :
    (A.upperAt r N hE s)⁻¹ * A.upperAt r N hE t = A.upperAt r N hE (t - s) := by
  apply towerPoint_injective E C.M
  rw [map_mul, map_inv, upperAt_spec, upperAt_spec, upperAt_spec, ← map_inv, ← map_mul,
    KostantRootMaps.fieldRootPoint_inv, ← fieldRootPoint_add]
  congr 2
  change -(s : Ω) + (t : Ω) = (t : Ω) - (s : Ω)
  rw [sub_eq_add_neg, add_comm]

theorem upperAt_integral_iff (h : C.Integral) {Q : UnramifiedStage F} (hQ : Q.Covers π)
    (s : Q.K) :
    A.upperAt r N hQ.fixing_le s ∈ (A.levi.baseChangeValued Q.K).integralPoints ↔ s ∈ 𝒪[Q.K] := by
  rw [← towerPoint_stage_integral_iff, upperAt_spec, overField_mem_modelPoints_iff,
    ← Q.integral_iff]
  exact A.upper_integral_iff N r h N.mem.1 _

theorem upperAt_pole (h : C.Integral) {Q : UnramifiedStage F} (hQ : Q.Covers π)
    (s : Q.Kˣ) (hs : (Plancherel.fieldOrderUnits Q.K s).toAdd = -1) :
    A.upperAt r N hQ.fixing_le s ∉ (A.levi.baseChangeValued Q.K).integralPoints := by
  rw [upperAt_integral_iff _ _ _ h hQ, ← FML.ord_nonneg_iff_mem_integer,
    Plancherel.fieldOrderUnits_ord, WithTop.coe_nonneg, hs]
  decide

end LocalLevi.ToralModel
end Langlands.Endoscopy.Weighted
