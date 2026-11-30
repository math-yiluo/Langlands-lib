import Langlands.Geometry.Building.RootModelLieImage
import Langlands.Geometry.Building.RootFiberCoordinateLattice
import Langlands.Geometry.Building.KPUnramifiedRootFiberOneStabilizerStatement
import Langlands.GroupScheme.Rational.RootPointLieBaseChange

/-! # The points of the root models over the unramified integers in weight coordinates -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj Matrix
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

private instance rootModelUnramifiedAffineHom {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).obj H).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd H.X.hom (algebraBaseMap F (UnramifiedClosure F)))
  infer_instance

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

/-- Every affine root of `P` vanishes somewhere on the apartment: its derivative is the root form
of a relative root, which is nonzero. -/
theorem exists_affineRoot_eq_zero (ψ : P.affineRoots) : ∃ z : P.Apartment, ψ.1 z = 0 := by
  have hne : ψ.1.linear ≠ 0 := by
    rw [P.affineRootDerivative_spec ψ]
    exact Langlands.BruhatTits.SpecialCompact.rootForm_ne_zero_of_split
      P.isMaximalSplitTorus.isSplitSubtorus.1 P.i _
  obtain ⟨w, hw⟩ : ∃ w, ψ.1.linear w ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (LinearMap.ext h)
  obtain ⟨x⟩ : Nonempty P.Apartment := inferInstance
  refine ⟨(-(ψ.1 x) / ψ.1.linear w) • w +ᵥ x, ?_⟩
  rw [AffineMap.map_vadd, LinearMap.map_smul, smul_eq_mul, div_mul_cancel₀ _ hw,
    vadd_eq_add, neg_add_cancel]

variable (hU : AffineRootGroupModelStatement.{u}) (hP : P.SatisfiesApartmentAxioms)

set_option maxHeartbeats 2000000 in
/-- The integral points of `𝒰_ψ` over the integers of `K`, mapped to `G(K)`, are the points of
`U_a(K)` in `G(K)^1` fixing the lift of any zero of `ψ` (the defining property of the chosen
root model). -/
theorem affineRootModel_baseChangeUnramified_map (ψ : P.affineRoots)
    (t : P.UnramifiedComparisonTorus) (L : t.ApartmentLift) (z : P.Apartment)
    (hz : ψ.1 z = 0) :
    (P.affineRootModel hU hP ψ).baseChangeUnramified.integralPoints.map (rationalPoints.map
        ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
          (P.rootGroupInclusion (P.affineRootDerivative ψ)))) =
      (rationalPoints.map ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
          (P.rootGroupInclusion (P.affineRootDerivative ψ)))).range ⊓
        L.buildingData.oneStabilizer (L.buildingData.apartmentMap (L.e z)) :=
  (hU F G P hP ψ (P.affineRootDerivative ψ) (P.affineRootDerivative_spec ψ)
    (P.rootGroupScheme (P.affineRootDerivative ψ)) (P.rootGroupInclusion (P.affineRootDerivative ψ))
    (P.rootGroupInclusion_isRepresentedBy (P.affineRootDerivative ψ))).choose_spec.2.2.1 t L z hz

set_option maxHeartbeats 4000000 in
/-- **The root model over the unramified integers in weight coordinates.** For an affine root `ψ`
whose derivative `a` has no higher multiples, the integral points of `𝒰_ψ` over the integers
of `K` are, in the weight coordinates of `U_a` extended to `K`, the `𝒪_K`-combinations of the
columns of an invertible matrix. The input is the description of the depth-zero fixer of a
lifted apartment point in `U_a(K)` (`UnramifiedRootFiberOneStabilizerStatement`). -/
theorem affineRootModel_baseChangeUnramified_coordinateLattice
    (hfix : UnramifiedRootFiberOneStabilizerStatement.{u}) (ψ : P.affineRoots)
    (hhigh : RelativeRoot.HasNoHigherRoots P.i (P.affineRootDerivative ψ).1) :
    ∃ B : (Matrix (Fin (P.rootGroupWeightCoordinates (P.affineRootDerivative ψ) hhigh).1)
      (Fin (P.rootGroupWeightCoordinates (P.affineRootDerivative ψ) hhigh).1)
      (inertiaFixedField F))ˣ,
    ∀ g, g ∈ (P.affineRootModel hU hP ψ).baseChangeUnramified.integralPoints ↔
      ∃ c : Fin (P.rootGroupWeightCoordinates (P.affineRootDerivative ψ) hhigh).1 →
          fixedFieldIntegers F,
        RelativeRoot.rationalCoordinateVector
            (RelativeRoot.vectorBaseChangeCoordinates
              (P.rootGroupWeightCoordinates (P.affineRootDerivative ψ) hhigh).2.1
              (inertiaFixedField F)) g =
          (B : Matrix _ _ (inertiaFixedField F)) *ᵥ
            (algebraMap (fixedFieldIntegers F) (inertiaFixedField F) ∘ c) := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  obtain ⟨z, hz⟩ := P.exists_affineRoot_eq_zero ψ
  let t := P.unramifiedApartmentLift.1
  let L := P.unramifiedApartmentLift.2
  have hS := P.isMaximalSplitTorus.isSplitSubtorus.1
  have hGK : IsConnectedReductive (baseChanged F (UnramifiedClosure F) G) :=
    connectedReductiveFieldExtensionStatement F (UnramifiedClosure F) G P.isConnectedReductive
  have : Smooth (baseChanged F (UnramifiedClosure F) G).X.hom := hGK.smooth
  have haK := ((mem_roots_baseChange_iff (K := UnramifiedClosure F) G P.S hS P.i
    (P.affineRootDerivative ψ)).mpr (P.affineRootDerivative ψ).2).1
  obtain ⟨B, hB⟩ := exists_rootFiber_coordinateLattice hGK (MaximalUnramified.isQuasiSplit F hGK)
    t.upstairsInclusion t.isMaximalSplitTorus
    (hS.baseChange (algebraBaseMap F (UnramifiedClosure F)))
    ((CommGroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map t.f)
    (UnramifiedComparisonTorus.ApartmentLift.fieldFactorization (t := t)) haK
    (hhigh.baseChange (K := UnramifiedClosure F) hS P.i)
    (RelativeRoot.rootSubgroup_isRepresentedBy_baseChange (K := UnramifiedClosure F) P.i
      (P.affineRootDerivative ψ).1 (P.rootGroupInclusion_isRepresentedBy _))
    ((P.rootGroupWeightCoordinates (P.affineRootDerivative ψ) hhigh).2.2.rootBaseChange
      (K := UnramifiedClosure F) P.i (P.affineRootDerivative ψ).1
      (P.rootGroupInclusion_isRepresentedBy _))
    (MaximalUnramified.valuation F) (MaximalUnramified.valuation_surjective F)
    (MaximalUnramified.valuationSubring_isHenselian F) L.apartment L.centralizer
    L.isOmegaCompatible (L.e z)
  refine ⟨B, fun g => ?_⟩
  have hmodel := P.affineRootModel_baseChangeUnramified_map hU hP ψ t L z hz
  rw [hfix F G P t L z (P.affineRootDerivative ψ) _ _
    (P.rootGroupInclusion_isRepresentedBy _)] at hmodel
  have hinj : Function.Injective (rationalPoints.map
      ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
        (P.rootGroupInclusion (P.affineRootDerivative ψ)))) := by
    have : Mono ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
        (P.rootGroupInclusion (P.affineRootDerivative ψ))).hom.hom :=
      (RelativeRoot.rootSubgroup_isRepresentedBy_baseChange (K := UnramifiedClosure F) P.i
        (P.affineRootDerivative ψ).1 (P.rootGroupInclusion_isRepresentedBy _)).1
    intro x y h
    exact (cancel_mono _).mp h
  rw [← Subgroup.mem_map_iff_mem hinj, hmodel]
  refine (hB g).trans ⟨fun ⟨c, hc⟩ => ⟨fun j => ⟨(c j : inertiaFixedField F),
    (MaximalUnramified.mem_valuationSubring_iff F _).1 (c j).2⟩, hc⟩,
    fun ⟨c, hc⟩ => ⟨fun j => ⟨(c j : inertiaFixedField F),
    (MaximalUnramified.mem_valuationSubring_iff F _).2 (c j).2⟩, hc⟩⟩

/-- **`Lie(𝒰_ψ) = θ(𝒰_ψ(𝒪))` for roots without higher multiples**, from the description of the
depth-zero fixer of a lifted apartment point in `U_a(K)`. -/
theorem rootModelLieImage_of_oneStabilizer
    (hfix : UnramifiedRootFiberOneStabilizerStatement.{u}) (ψ : P.affineRoots)
    (hhigh : RelativeRoot.HasNoHigherRoots P.i (P.affineRootDerivative ψ).1) :
    P.RootModelLieImage hU hP ψ hhigh := by
  obtain ⟨B, hB⟩ := P.affineRootModel_baseChangeUnramified_coordinateLattice hU hP hfix ψ hhigh
  exact P.rootModelLieImage_of_coordinateLattice hU hP ψ hhigh B hB

/-- **The root-block isomorphism for roots `a` with `2a` not a root**, from the description of
the depth-zero fixer of a lifted apartment point in `U_a(K)`. -/
theorem rootBlock_hasMoyPrasadQuotientIso_of_double_not_mem
    (hfix : UnramifiedRootFiberOneStabilizerStatement.{u}) (hZ : CentralizerModelStatement.{u})
    (hOrder : MinimalCongruentOrderStatement.{u}) (x : P.Apartment) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∉ relativeRoots P.i) (r s : NNReal) :
    HasMoyPrasadQuotientIso
      (Subgroup.closure (P.apartment.filtrationBlock x (fun _ => (r : ℝ)) α.1))
      (Subgroup.closure (P.apartment.filtrationBlock x (fun _ => (s : ℝ)) α.1))
      ((P.lieFiltrationData hZ hU hOrder hP).rootBlockLie x α r).toAddSubgroup
      ((P.lieFiltrationData hZ hU hOrder hP).rootBlockLie x α s).toAddSubgroup :=
  P.rootBlock_hasMoyPrasadQuotientIso_of_rootModelLieImage hZ hU hOrder hP x α h2a
    (fun ψ hhigh _ => P.rootModelLieImage_of_oneStabilizer hU hP hfix ψ hhigh) r s

end ParahoricBuildingData

end Langlands.Geometry.Building
