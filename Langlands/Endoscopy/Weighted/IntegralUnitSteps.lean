import Langlands.Endoscopy.Weighted.IntegralPinnedWeyl
import Langlands.Endoscopy.Weighted.PinnedUnramifiedDescent
import Langlands.Endoscopy.Weighted.FacetCocharacterDescent
import Langlands.GroupScheme.IntegralModel.UnramifiedGenericSplitTorus
import Langlands.Geometry.Building.CocharacterUniformizerEvaluation
import Langlands.Geometry.Building.KPParahoricContractionProof

/-! # Integral simple transitions at unit root values -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GeometricLie
open Geometry.Building SplitIntegralPinning LocalGalois PinnedTransition
open GroupScheme.GaloisPointComparison GroupScheme.CocharacterUniformizer
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 14000

/-- A cocharacter of the generic torus sends a unit of the ring into the model. -/
theorem integral_cocharacter {R k : Type u} [CommRing R] [IsDomain R] [Field k]
    [Algebra R k] [IsFractionRing R k]
    {G : GroupScheme (Spec (CommRingCat.of k))} (M : IntegralModel R k G)
    {I : Type u} [Fintype I] (j : splitTorus (Spec (CommRingCat.of R)) I ⟶ M.group)
    (hj : IsClosedSubgroup j) {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (f : T.toGrp ⟶ G) (φ : (coordTorus k I).toGrp ≅ T.toGrp)
    (hφ : M.genericSplitTorusHom j = φ.hom ≫ f)
    (c : cocharacterLattice T) (s : kˣ) (hs : ∃ x : Rˣ, Units.map (algebraMap R k : R →* k) x = s) :
    rationalPoints.map f (cocharacterPoints k T c s) ∈ M.integralPoints := by
  obtain ⟨x, hx⟩ := hs
  let d : cocharacterLattice (coordTorus k I) := c ≫
    (CommGroupScheme.isoOfGroupIso (T := coordTorus k I) φ).inv
  let t := cocharacterPoints k (coordTorus k I) d s
  have hu (i : I) : ∃ y : Rˣ, Units.map (algebraMap R k : R →* k) y =
      torusCharEval (coordTorus k I) (splitTorus.proj _ I i) t := by
    refine ⟨x ^ latticePairing (coordTorus k I) (splitTorus.proj _ I i) d, ?_⟩
    rw [map_zpow, hx]
    exact (rationalCharacterEval_cocharacterPoints k (coordTorus k I) _ d s).symm
  have h := (M.genericSplitTorusValue_mem_integralPoints_iff j hj _).2 hu
  rw [IntegralModel.genericSplitTorusValue, ← eq_pointsEquiv_symm_torusCharEval, hφ] at h
  change (cocharacterPoints k T c s ≫ φ.inv.hom.hom) ≫ (φ.hom ≫ f).hom.hom ∈ M.integralPoints at h
  rw [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id_assoc] at h
  exact h

/-- Restrict a cocharacter on the generic torus to a homomorphism from
the units of the integral ring into the integral-point subgroup. -/
def integralCocharacter {R k : Type u} [CommRing R] [IsDomain R] [Field k]
    [Algebra R k] [IsFractionRing R k]
    {G : GroupScheme (Spec (CommRingCat.of k))} (M : IntegralModel R k G)
    {I : Type u} [Fintype I] (j : splitTorus (Spec (CommRingCat.of R)) I ⟶ M.group)
    (hj : IsClosedSubgroup j) {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (f : T.toGrp ⟶ G) (φ : (coordTorus k I).toGrp ≅ T.toGrp)
    (hφ : M.genericSplitTorusHom j = φ.hom ≫ f) (c : cocharacterLattice T) :
    Rˣ →* M.integralPoints :=
  ((rationalPoints.map f).comp ((cocharacterPoints k T c).comp
    (Units.map (algebraMap R k : R →* k)))).codRestrict M.integralPoints
      (fun x => integral_cocharacter M j hj f φ hφ c _ ⟨x, rfl⟩)

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "K" => SeparableClosure F
local notation "O" => extensionIntegers F (SeparableClosure F)
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

private theorem lift_unit (s : Kˣ) (hs : ν s.val = 0) :
    ∃ x : Oˣ, Units.map (algebraMap O K : O →* K) x = s := by
  have hi : ν (s⁻¹).val = 0 := by
    simpa only [Units.mul_inv, AddValuation.map_one, hs, zero_add] using
      (AddValuation.map_mul (ν) s.val (s⁻¹).val).symm
  obtain ⟨x, hx⟩ := (Facet.integers_iff s.val).mp hs.ge
  obtain ⟨y, hy⟩ := (Facet.integers_iff (s⁻¹).val).mp hi.ge
  have he : x*y = 1 := by
    apply IsFractionRing.injective O K
    rw [map_mul, hx, hy, Units.mul_inv, map_one]
  exact ⟨⟨x,y,he,(mul_comm _ _).trans he⟩, Units.ext hx⟩

variable {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
local notation "P" => C.P.toSplitPinning
local notation "B" => Lie.affineBaseChangeEquiv F (SeparableClosure F) C.M (SeparableClosure F)

/-- The coroot factor of each simple transition has integral geometric image. -/
theorem LocalLevi.ToralModel.coroot_mem (A : C.ToralModel) (a : C.P.rootIndex)
    (s : Kˣ) (hs : ν s.val = 0) :
    B (cartanCoroot P a s ≫ (P).inclusion.hom.hom) ∈ modelPoints A.levi := by
  obtain ⟨I, hI, j, φ, hj, -, hφ⟩ := A.exists_splitTorus
  let c := (P).rootDatum.coroot a
  let x := rationalPoints.map (P).inclusion (cocharacterPoints K (P).torus c s)
  have he : B (cartanCoroot P a s ≫ (P).inclusion.hom.hom) = baseChangeCoeffEquiv F K C.M x := by
    rw [cartanCoroot, Category.assoc]
    change Facet.CocharacterDescent.value (CommGroupScheme.groupHom c ≫ (P).inclusion) s = _
    rw [Facet.CocharacterDescent.value_eq]
    apply Over.OverMorphism.ext
    rw [affineCocharacterValue_left, baseChangeCoeffEquiv_left, Grp.comp_hom_hom,
      Over.comp_left, ← Category.assoc]
    rfl
  rw [he, modelPoints, IntegralModel.mem_coefficientIntegralPoints_iff, MulEquiv.symm_apply_apply]
  obtain ⟨u, hu⟩ := lift_unit s hs
  dsimp only [x]
  rw [← hu]
  exact (integralCocharacter A.splitModel j hj (P).inclusion φ hφ c u).property

namespace LocalLieFamily
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)

/-- The subgroup generated by all simple steps at units is integral. -/
theorem unitSteps_le (h : U.Integral) (A : C.ToralModel) :
    U.unitSteps ≤ modelPoints A.levi := by
  rw [unitSteps, stepGroup, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
  rintro _ ⟨a, s, hs, rfl⟩
  change B (step U.r a s) ∈ modelPoints A.levi
  rw [step, map_mul]
  refine mul_mem (A.coroot_mem a.val s hs) ?_
  let x := LocalSplitCell.weylPoint (U.r.pos a) (U.r.neg a)
  have he : B (representative U.r a) = baseChangeCoeffEquiv F K C.M x := by
    rw [representative, constantPoint_eq_sectionsCoeffEquiv]
    apply Over.OverMorphism.ext
    rw [Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left, baseChangeCoeffEquiv_left]
  rw [he, modelPoints, IntegralModel.mem_coefficientIntegralPoints_iff, MulEquiv.symm_apply_apply]
  exact U.weyl_mem h A a

end LocalLieFamily
end Langlands.Endoscopy.Weighted
