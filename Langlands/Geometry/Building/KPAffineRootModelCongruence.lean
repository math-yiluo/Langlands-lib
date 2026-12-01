import Langlands.Geometry.Building.KPMoyPrasadLieSpanLower
import Langlands.BruhatTits.IntegralModels.MinimalCongruentFactorModels
import Langlands.BruhatTits.IntegralModels.MultipliableRootBlockModels
import Langlands.GroupScheme.Dilatation.StructureProof
import Langlands.GroupScheme.Dilatation.CongruenceModelBaseChangeProof
import Langlands.GroupScheme.Rational.RelativeRootGroupAbsoluteGenerationProof
import Langlands.GroupScheme.Rational.StandardRepresentability
import Langlands.GroupScheme.IntegralModel.FixedFieldExtension
import Langlands.GroupScheme.IntegralModel.SmoothHomExtensionProof
import Langlands.Geometry.Building.KPOptimalPoints

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

private instance rootCongruenceBaseChangeAffineHom
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] :
    IsAffineHom (baseChanged F (UnramifiedClosure F) H).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd H.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

variable (hU : AffineRootGroupModelStatement.{u}) (hP : P.SatisfiesApartmentAxioms)

set_option maxHeartbeats 2000000 in
/-- **The lifted root filtrations in the congruence subgroups of `𝒰_ψ` over the integers of
`K`.** Let `ψ` be an affine root with derivative `a` and `z` a zero of `ψ`. For every upper root
`c` restricting to a positive multiple of `a` and every `n ≥ 1`, the group `U_{c, L.e z, n}`
lies in the image of the `n`-th congruence subgroup of the base change of `𝒰_ψ` to the integers
of `K`. -/
theorem filtration_le_affineRootModel_congruenceSubgroupAt (ψ : P.affineRoots)
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)
    (z : P.Apartment) (hz : ψ.1 z = 0) {c : characterLattice L.buildingData.S}
    (hc : c ∈ L.rootFiber (P.affineRootDerivative ψ)) (n : ℕ+) :
    L.buildingData.filtration (L.e z) c (((n : ℕ) : ℝ≥0) : ℝ) ≤
      ((P.affineRootModel hU hP ψ).baseChangeUnramified.congruenceSubgroupAt n).map
        (rationalPoints.map ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
          (P.rootGroupInclusion (P.affineRootDerivative ψ)))) := by
  have hmono : Mono (Over.Hom.left L.buildingData.i.hom.hom) :=
    UnramifiedComparisonTorus.extendedMono t
  have hjK := RelativeRoot.rootSubgroup_isRepresentedBy_baseChange (K := UnramifiedClosure F)
    P.i (P.affineRootDerivative ψ).1 (P.rootGroupInclusion_isRepresentedBy _)
  obtain ⟨Uc, qc, hqc, hqcl, -⟩ := RelativeRoot.rootSubgroupRealization (UnramifiedClosure F) _
    L.buildingData.isConnectedReductive _ L.buildingData.i L.buildingData.isMaximalSplitTorus
    c hc.1
  have hUc : IsAffineHom Uc.X.hom := by
    have : IsClosedImmersion qc.hom.hom.left := hqcl
    rw [← qc.hom.hom.w]
    infer_instance
  obtain ⟨m, -, hm, hmc⟩ := hc.2
  have hle := RelativeRoot.subgroup_le_subgroup_comp_torusHom_of_nsmul
    ((CommGroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map t.f)
    t.upstairsInclusion hm hmc.symm
  rw [UnramifiedComparisonTorus.ApartmentLift.fieldFactorization (t := t)] at hle
  have hincl := SubgroupFunctor.IsRepresentedBy.inclusionHom_comp hqc hjK hle
  set incl := hqc.inclusionHom hjK hle
  obtain ⟨N, hN, -, hNpts, hNcong⟩ := BruhatTits.IntegralModels.exists_rootBlockModel
    BruhatTits.IntegralModels.multipliableRootBlockModel L.buildingData (L.e z) ⟨c, hc.1⟩ qc hqc 0
  have hinj : Function.Injective (rationalPoints.map
      ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
        (P.rootGroupInclusion (P.affineRootDerivative ψ)))) := by
    have : Mono ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
        (P.rootGroupInclusion (P.affineRootDerivative ψ))).hom.hom := hjK.1
    intro x y h
    exact (cancel_mono _).mp h
  have hcomp : ∀ g : rationalPoints Uc, rationalPoints.map
      ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
        (P.rootGroupInclusion (P.affineRootDerivative ψ))) (rationalPoints.map incl g) =
      rationalPoints.map qc g := by
    intro g
    simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using
      congrArg (fun f : Uc ⟶ baseChanged F (UnramifiedClosure F) G => g ≫ f.hom.hom) hincl
  have hblock : ∀ s : ℝ, L.buildingData.apartment.filtrationBlock (L.e z) (fun _ => s) c ⊆
      (L.buildingData.rootFiltrationSpan (L.e z) (L.rootFiber (P.affineRootDerivative ψ)) s :
        Set (rationalPoints (baseChanged F (UnramifiedClosure F) G))) := by
    rintro s _ ⟨u, hu, v, hv, rfl⟩
    refine Subgroup.mul_mem _ (Subgroup.mem_iSup_of_mem c (Subgroup.mem_iSup_of_mem hc hu)) ?_
    by_cases h2 : 2 • c ∈ relativeRoots t.upstairsInclusion
    · rw [KPApartmentData.doubleFiltration_of_mem _ _ _ _ h2] at hv
      have h2c : 2 • c ∈ L.rootFiber (P.affineRootDerivative ψ) := by
        have h11 : 1 • c + 1 • c = 2 • c := by rw [one_nsmul, two_nsmul]
        rw [← h11]
        exact (L.rootFiber_closed (P.affineRootDerivative ψ)).2 c hc c hc 1 1 one_pos one_pos
          (by rw [h11]; exact h2)
      exact Subgroup.mem_iSup_of_mem (2 • c) (Subgroup.mem_iSup_of_mem h2c hv)
    · rw [KPApartmentData.doubleFiltration_of_not_mem _ _ _ _ h2] at hv
      rw [Subgroup.mem_bot.1 hv]
      exact one_mem _
  obtain ⟨φ⟩ := IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F
    Uc _ incl N (P.affineRootModel hU hP ψ).baseChangeUnramified hN (fun g hg => by
      rw [← Subgroup.mem_map_iff_mem hinj,
        P.affineRootModel_baseChangeUnramified_map hU hP ψ t L z hz,
        unramifiedRootFiberOneStabilizer F G P t L z _ _ _
          (P.rootGroupInclusion_isRepresentedBy _), hcomp]
      apply hblock
      have hmem : rationalPoints.map qc g ∈
          ((N.integralPoints.map (rationalPoints.map qc) :
            Subgroup (rationalPoints (baseChanged F (UnramifiedClosure F) G))) :
              Set (rationalPoints (baseChanged F (UnramifiedClosure F) G))) :=
        Subgroup.mem_map_of_mem _ hg
      rw [hNpts] at hmem
      exact hmem)
  intro g hg
  have hgb : g ∈ L.buildingData.apartment.filtrationBlock (L.e z)
      (fun _ => (((0 : ℝ≥0) + ((n : ℕ) : ℝ≥0) : ℝ≥0) : ℝ)) c := by
    apply KPApartmentData.filtration_subset_filtrationBlock
    rw [zero_add]
    exact hg
  rw [← hNcong n] at hgb
  obtain ⟨g', hg', rfl⟩ := hgb
  exact ⟨rationalPoints.map incl g', φ.map_mem_congruenceSubgroupAt n hg', hcomp g'⟩

set_option maxHeartbeats 2000000 in
/-- **`U_{ψ+2}` lies in the second congruence subgroup of `𝒰_ψ`.** For an affine root `ψ` with
derivative `a`, the affine root group `U_{ψ+2}` lies in the image in `G(F)` of the second
congruence subgroup `ker(𝒰_ψ(𝒪[F]) → 𝒰_ψ(𝒪[F]/𝔪²))` of the root model `𝒰_ψ`. -/
theorem affineRootGroup_add_two_le (ψ : P.affineRoots) :
    P.affineRootGroup (P.affineRootDerivative ψ) (ψ.1 + AffineMap.const ℝ P.Apartment 2) ≤
      ((P.affineRootModel hU hP ψ).congruenceSubgroupAt 2).map
        (rationalPoints.map (P.rootGroupInclusion (P.affineRootDerivative ψ))) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let t := P.unramifiedApartmentLift.1
  let L : t.ApartmentLift := P.unramifiedApartmentLift.2
  have hmono : Mono (Over.Hom.left L.buildingData.i.hom.hom) :=
    UnramifiedComparisonTorus.extendedMono t
  let ψ₁ : P.affineRoots := ⟨ψ.1 + AffineMap.const ℝ P.Apartment 2,
    P.toValuationBuildingData.add_two_mem_affineRoots ψ.2⟩
  have hψ₁ : ψ₁.1.linear = rootForm P.i (P.affineRootDerivative ψ) := by
    change (ψ.1 + AffineMap.const ℝ P.Apartment 2).linear = _
    rw [AffineMap.add_linear, AffineMap.const_linear, add_zero]
    exact P.affineRootDerivative_spec ψ
  obtain ⟨M₁, hM₁, -, hM₁K, hM₁F⟩ := hU F G P hP ψ₁ (P.affineRootDerivative ψ) hψ₁
    (P.rootGroupScheme (P.affineRootDerivative ψ)) (P.rootGroupInclusion (P.affineRootDerivative ψ))
    (P.rootGroupInclusion_isRepresentedBy (P.affineRootDerivative ψ))
  obtain ⟨z, hz⟩ := P.exists_affineRoot_eq_zero ψ
  obtain ⟨z₁, hz₁⟩ := P.exists_affineRoot_eq_zero ψ₁
  have hz₁' : ψ.1 z₁ = -2 := by
    have h0 : ψ.1 z₁ + 2 = 0 := hz₁
    linarith
  have hinj : Function.Injective (rationalPoints.map
      ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
        (P.rootGroupInclusion (P.affineRootDerivative ψ)))) := by
    have : Mono ((GroupScheme.baseChange (baseMap F (UnramifiedClosure F))).map
        (P.rootGroupInclusion (P.affineRootDerivative ψ))).hom.hom :=
      (RelativeRoot.rootSubgroup_isRepresentedBy_baseChange (K := UnramifiedClosure F) P.i
        (P.affineRootDerivative ψ).1 (P.rootGroupInclusion_isRepresentedBy _)).1
    intro x y h
    exact (cancel_mono _).mp h
  have hK : M₁.baseChangeUnramified.integralPoints ≤
      (P.affineRootModel hU hP ψ).baseChangeUnramified.congruenceSubgroupAt 2 := by
    rw [← Subgroup.map_le_map_iff_of_injective hinj, hM₁K t L z₁ hz₁,
      unramifiedRootFiberOneStabilizer F G P t L z₁ (P.affineRootDerivative ψ) _ _
        (P.rootGroupInclusion_isRepresentedBy _)]
    refine iSup₂_le fun b hb => ?_
    obtain ⟨m, hm, heq⟩ := L.exists_filtration_lift_eq ψ.1 (P.affineRootDerivative ψ)
      (P.affineRootDerivative_spec ψ) z₁ z hb
    rw [heq, hz₁', hz]
    refine le_trans (L.buildingData.apartment.filtration_antitone (L.e z) b ?_)
      (P.filtration_le_affineRootModel_congruenceSubgroupAt hU hP ψ L z hz hb 2)
    have h2 : ((2 : ℕ+) : ℕ) = 2 := rfl
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [h2]
    push_cast
    nlinarith
  rw [← hM₁F]
  refine Subgroup.map_mono ?_
  rw [← IntegralModel.integralPoints_congruenceModel _ hϖ 2,
    M₁.integralPoints_eq_comap_baseChangeUnramified,
    ((P.affineRootModel hU hP ψ).congruenceModel hϖ
      ((2 : ℕ+) : ℕ)).integralPoints_eq_comap_baseChangeUnramified,
    IntegralModel.baseChangeUnramified_congruenceModel_integralPoints _ hϖ 2]
  exact Subgroup.comap_mono hK

end ParahoricBuildingData

end Langlands.Geometry.Building
