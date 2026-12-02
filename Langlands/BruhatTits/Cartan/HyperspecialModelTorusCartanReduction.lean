import Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanStatement
import Langlands.GroupScheme.IntegralModel.HyperspecialModelTorusCentralizerStatement
import Langlands.GroupScheme.IntegralModel.SplitTorusConjugacy
import Langlands.GroupScheme.IntegralModel.LocalSmoothness
import Langlands.GroupScheme.Rational.CrossTorusWeylTransport
import Langlands.BruhatTits.IntegralModels.DepthZeroInduction
import Langlands.BruhatTits.Cartan.AvailableCartanProof
import Langlands.Geometry.Building.SpecialPointGlobalFixedLocus
import Langlands.Geometry.Building.UnramifiedDescentOfGroupAxiomsProof
import Langlands.Geometry.Building.GroupAxiomsExistenceProof
import Langlands.Geometry.Building.UnramifiedApartmentDescentProof
import Langlands.Geometry.Building.FullValidity.DatumTransport.Base
import Langlands.GroupScheme.IntegralModel.UnramifiedSpecialStabilizerProof
import Langlands.GroupScheme.IntegralModel.BuildingComparisonUnramifiedReduction
import Langlands.GroupScheme.IntegralModel.UnramifiedSmoothHomExtensionProof
import Langlands.GroupScheme.IntegralModel.UnramifiedBuildingSemilinearAction
import Langlands.GroupScheme.IntegralModel.UnramifiedModelDescent
import Langlands.GroupScheme.IntegralModel.Iso
import Langlands.BruhatTits.IntegralModels.CommonTorusMaximality

/-!
# Reduction of the hyperspecial Cartan decomposition to the centralizer factorization

`hyperspecialModelTorusCartan_of_centralizer` proves that
`Langlands.GroupScheme.IntegralModel.HyperspecialModelTorusCentralizerStatement` implies
`Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanStatement` (Getz–Hahn, Theorem B.5.4,
covering part). Let `K = M(𝒪[F])` and let `i` be the generic fibre of the maximal split torus
`j : S → M`. The proof combines:

* building data satisfying the group axioms and unramified descent, in which `K` is the
  norm-one stabilizer of a special point `g₀ · x` and the identity of `G` extends to a
  homomorphism from the model of `{g₀ · x}` to `M`;
* the Cartan decomposition at `x`, translated by `g₀`, which gives `G(F) = K · Z · K` for the
  centralizer `Z` of `Int(g₀) ∘ i_D`;
* the integral torus of the model of `{g₀ · x}`, mapped into `M`;
* integral conjugacy of maximal split tori of `M` (Getz–Hahn, Lemma B.5.3), which conjugates
  `Z` into the centralizer of `i` by an element of `K`.

The centralizer factorization then writes a centralizing point as `k · i(s)` with `k ∈ K`.
This file proves the implication and does not prove the centralizer factorization.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.BruhatTits.Cartan

section Conjugation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugation by `g` maps the centralizer of `i` onto the centralizer of `j` when
`i ≫ Int(g) = e ≫ j` for an isomorphism `e` of the sources. -/
theorem conj_mem_centralizerPoints_of_comm
    {T T' : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
    {j : T'.toGrp ⟶ G} (e : T ≅ T') (g : rationalPoints G)
    (h : i ≫ (G.innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ j)
    {c : rationalPoints G} (hc : c ∈ centralizerPoints i) :
    g * c * g⁻¹ ∈ centralizerPoints j := by
  have h' := mem_centralizerPoints_transport e (G.innerIso g) h hc
  rwa [comp_innerIso_hom, constantPoint_self] at h'

/-- Integral conjugacy of maximal split tori of a model with connected reductive special fibre
(Getz–Hahn Lemma B.5.3) conjugates their centralizers by an integral point. -/
theorem exists_integralPoint_conj_centralizerPoints
    (M : IntegralModel ↥𝒪[F] F G) (hG : IsConnectedReductive G)
    (hM : IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group))
    {S T : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))}
    (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus T.toGrp)
    {j : S.toGrp ⟶ M.group} {j₀ : T.toGrp ⟶ M.group}
    (hj : IsClosedSubgroup j) (hj₀ : IsClosedSubgroup j₀)
    (hjF : IsMaximalSplitTorus (M.genericTorusMap S j))
    (hj₀F : IsMaximalSplitTorus (M.genericTorusMap T j₀)) :
    ∃ k ∈ M.integralPoints, ∀ c ∈ centralizerPoints (M.genericTorusMap T j₀),
      k⁻¹ * c * k ∈ centralizerPoints (M.genericTorusMap S j) := by
  let : HenselianLocalRing ↥𝒪[F] := IntegralModels.henselianLocalRing_integer
  let : ConnectedSpace
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group).X.left :=
    hM.connectedSpace
  let A := M.henselianSplitTorusConjugator (k := 𝓀[F])
    (M.isSmooth_of_reductive_localField hG hM) IsLocalRing.residue_surjective hG hS hT
    hj hj₀ hjF hj₀F
  refine ⟨A.genericPoint M, A.genericPoint_mem_integralPoints M, fun c hc => ?_⟩
  have h := conj_mem_centralizerPoints_of_comm
    ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).mapIso A.torusIso).symm
    (A.genericPoint M)⁻¹ (A.inverse_generic_comm M) hc
  rw [inv_inv] at h
  exact h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Precomposing a torus embedding with any homomorphism of tori keeps its centralizing
points centralizing. -/
theorem mem_centralizerPoints_comp
    {T T' : CommGroupScheme (Spec (CommRingCat.of F))} (e : T.toGrp ⟶ T'.toGrp)
    {i : T'.toGrp ⟶ G} {c : rationalPoints G} (hc : c ∈ centralizerPoints i) :
    c ∈ centralizerPoints (e ≫ i) := by
  rw [mem_centralizerPoints] at hc ⊢
  rw [Category.assoc, hc]

end Conjugation

section Translate

open Langlands.Geometry.Building

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]

/-- The Cartan decomposition at a special apartment point `x` of a building datum
satisfying the group axioms, translated by `g₀`: every point of `G(F)` lies in
`K · Z · K`, where `K` is the norm-one stabilizer of `g₀ · x` and `Z` is the centralizer
of the translated torus `Int(g₀) ∘ i`. -/
theorem exists_compactStabilizer_centralizer_compactStabilizer
    (D : KPBuildingDatum G) (hD : D.SatisfiesGroupAxioms) (x : D.base.Apartment)
    (hx : AffineRootSystem.IsSpecialPoint D.base.affineRoots x)
    (g₀ g : rationalPoints G) :
    ∃ k₁ ∈ D.base.compactStabilizer (g₀ • D.base.apartmentMap x),
      ∃ c ∈ centralizerPoints (D.base.i ≫ (G.innerIso g₀).hom),
        ∃ k₂ ∈ D.base.compactStabilizer (g₀ • D.base.apartmentMap x),
          g = k₁ * c * k₂ := by
  let : Smooth G.X.hom := D.base.isConnectedReductive.smooth
  obtain ⟨ν, hν⟩ :=
    D.base.isMaximalSplitTorus.isSplitSubtorus.1.exists_genericCocharacter D.base.i
  have hA := hD.affineRootSystem.apartmentAxioms
  have hxv : D.base.apartment.IsSpecialApartmentVertex x :=
    ⟨hx, AffineRootSystem.isVertex_of_isSpecialPoint hA.isAffineRootSystem_affineRoots hx⟩
  have hcov := (Cartan.parahoricCartanConclusions_of_satisfiesGroupAxioms D hD ν hν x hxv).1
  have hmem : g₀⁻¹ * g * g₀ ∈ (Set.univ : Set (rationalPoints G)) := Set.mem_univ _
  rw [hcov] at hmem
  obtain ⟨a, ha, p₂, hp₂, hg⟩ := Set.mem_mul.mp hmem
  obtain ⟨p₁, hp₁, b, hb, rfl⟩ := Set.mem_mul.mp ha
  obtain ⟨z, -, rfl⟩ := hb
  have hP : ∀ p ∈ D.base.parahoricAt x,
      g₀ * p * g₀⁻¹ ∈ D.base.compactStabilizer (g₀ • D.base.apartmentMap x) :=
    fun p hp => D.base.conj_mem_compactStabilizer g₀
      (D.base.parahoricAt_le_compactStabilizer hA.topologyCompatible x hp)
  have hc : rationalPoints.map D.base.centralizer.j z ∈ centralizerPoints D.base.i := by
    rw [← torusCentralizer_carrier_base, ← D.base.centralizer.isRepresentedBy.2]
    exact ⟨z, rfl⟩
  refine ⟨g₀ * p₁ * g₀⁻¹, hP p₁ hp₁,
    g₀ * rationalPoints.map D.base.centralizer.j z * g₀⁻¹,
    conj_mem_centralizerPoints_of_comm (Iso.refl _) g₀ (Category.id_comp _).symm hc,
    g₀ * p₂ * g₀⁻¹, hP p₂ hp₂, ?_⟩
  calc g = g₀ * (g₀⁻¹ * g * g₀) * g₀⁻¹ := by group
    _ = _ := by rw [← hg]; group

end Translate

section Datum

open Langlands.Geometry.Building Langlands.BruhatTits.IntegralModels
open Langlands.GroupScheme.GaloisPointComparison Langlands.LocalGalois.Separable

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- A single apartment point is a bounded subset. -/
theorem isBoundedSubset_singleton [IsAffineHom G.X.hom] (D : KPBuildingDatum G)
    (x : D.base.Apartment) : D.base.toValuationBuildingData.IsBoundedSubset {x} :=
  fun f => by simpa only [Set.image_singleton] using (bddAbove_singleton : BddAbove ({f x} : Set ℝ))

private instance unramifiedBaseChangeAffineHom [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged F (inertiaFixedField F) G).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (inertiaFixedField F)))
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2000000 in
/-- Given building data `D` satisfying the group axioms together with unramified descent data
(an injective equivariant map `e` onto the Galois-fixed locus of an upper building `C`, and
the comparison of the models of bounded subsets), a model `M` with connected reductive special
fibre has `M(𝒪[F])` equal to the norm-one stabilizer of a special point `g₀ · x`, and the
identity of `G` extends to a homomorphism from the full model of `{g₀ · x}` to `M`. -/
theorem exists_special_modelHom_of_descent [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G)
    (hM : IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group))
    (D : KPBuildingDatum G) (hD : D.SatisfiesGroupAxioms)
    (C : MaximalUnramified.BuildingData F (baseChanged F (inertiaFixedField F) G))
    (Γ : MaximalUnramified.SemilinearApartmentData (G := G) C)
    (e : D.base.ReducedBuilding → C.ReducedBuilding) (hinj : Function.Injective e)
    (heq : ∀ (g : rationalPoints G) (x : D.base.ReducedBuilding),
      e (g • x) = rationalExtend F (inertiaFixedField F) G g • e x)
    (hrange : Set.range e =
      {y | ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F, Γ.action σ y = y})
    (E : UnramifiedZeroDatum F (baseChanged F (inertiaFixedField F) G))
    (hModels : D.HasUnramifiedModelComparison C e E) :
    ∃ (x : D.base.Apartment) (g₀ : rationalPoints G),
      AffineRootSystem.IsSpecialPoint D.base.affineRoots x ∧
      M.integralPoints = D.base.compactStabilizer (g₀ • D.base.apartmentMap x) ∧
      Nonempty ((D.models.model (BuildingModelIndex.ofApartment g₀ {x}
        (Set.singleton_nonempty x) (isBoundedSubset_singleton D x))).full.Hom M (𝟙 G)) := by
  obtain ⟨y, hy, hKy⟩ := IntegralModel.specialStabilizerStatement_of_unramified
    IntegralModel.unramifiedSpecialStabilizer
    (unramifiedBuildingDescentStatement_of_apartmentDescent unramifiedApartmentDescent)
    F G hG M hM D.base D.realization D.splitting hD.building hD.boundedSubgroups
    hD.affineStructure hD.affineRootSystem.rootReflections hD.affineRootSystem.apartmentAxioms
    hD.affineRootSystem.compatibleApartmentFacets hD.titsSystem
  obtain ⟨x', -, hMx', hunique⟩ := IntegralModel.unramifiedSpecialStabilizer F G hG M hM C
  have hxfix : ∀ g : rationalPoints (baseChanged F (inertiaFixedField F) G),
      g ∈ M.baseChangeUnramified.integralPoints → g • x' = x' := by
    intro g hg
    rw [hMx'] at hg
    exact (C.mem_oneStabilizer.mp hg).2
  have hx'fixed : x' ∈ {y | ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
      Γ.action σ y = y} := fun σ =>
    M.unramifiedIntegralImage_semilinearAction_eq_of_unique_fixed C Γ x' hxfix hunique σ
  rw [← hrange] at hx'fixed
  obtain ⟨z, rfl⟩ := hx'fixed
  have he' : ∀ (g : rationalPoints G) (w : D.base.ReducedBuilding),
      e (g • w) = rationalExtend F (UnramifiedClosure F) G g • e w := heq
  have hKz := M.integralPoints_eq_compactStabilizer_of_unramified D.base.toValuationBuildingData
    C e hinj he' z hMx'
  have hzy : z = y := D.base.eq_of_compactStabilizer_fixed_of_special_buildingPoint
    hD.affineRootSystem.apartmentAxioms D.base.hasOppositeFactorPairs
    hD.affineRootSystem.compatibleApartmentFacets.injective
    (fun _ => D.realization.hasCommonApartmentWith_of_isBuilding hD.building.isBuilding _) hy
    (fun g hg => (D.base.mem_compactStabilizer.mp (hKz ▸ hKy ▸ hg)).2)
  subst hzy
  obtain ⟨g₀, x, rfl, hx⟩ := hy
  refine ⟨x, g₀, hx, hKy, ?_⟩
  obtain ⟨N, hNfull, -, ⟨eN⟩, -⟩ := hModels
    (BuildingModelIndex.ofApartment g₀ {x} (Set.singleton_nonempty x)
      (isBoundedSubset_singleton D x))
    ⟨g₀, {x}, Set.singleton_nonempty x, isBoundedSubset_singleton D x, rfl⟩
  refine IntegralModel.unramifiedSmoothHomExtension F G G (𝟙 G) _ M
    (D.models.model _).full_smooth (fun g hg => ?_)
  rw [CategoryTheory.Functor.map_id]
  have hid : rationalPoints.map (𝟙 (baseChanged F (inertiaFixedField F) G)) g = g := by
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  rw [hid, hMx']
  rw [eN.integralPoints_eq, hNfull] at hg
  refine (IntegerValuationBuildingData.mem_oneStabilizer _).mpr ⟨hg.1, ?_⟩
  exact (mem_fixingSubgroup_iff _).mp hg.2 _
    ⟨_, ⟨x, rfl, rfl⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2000000 in
/-- For a model `M` with connected reductive special fibre there are building data satisfying
the group axioms, a special apartment point `x` and `g₀ ∈ G(F)` such that `M(𝒪[F])` is the
norm-one stabilizer of `g₀ · x`, and the identity of `G` extends to a homomorphism from the
full model of `{g₀ · x}` in the data to `M`. -/
theorem exists_datum_special_modelHom (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G)
    (hM : IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group)) :
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    ∃ D : KPBuildingDatum G, D.SatisfiesGroupAxioms ∧
      ∃ (x : D.base.Apartment) (g₀ : rationalPoints G),
        AffineRootSystem.IsSpecialPoint D.base.affineRoots x ∧
        M.integralPoints = D.base.compactStabilizer (g₀ • D.base.apartmentMap x) ∧
        Nonempty ((D.models.model (BuildingModelIndex.ofApartment g₀ {x}
          (Set.singleton_nonempty x) (isBoundedSubset_singleton D x))).full.Hom M (𝟙 G)) := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  obtain ⟨D₀, hD₀⟩ := groupAxiomsExistence F G hG
  obtain ⟨D, hD, hUR, -⟩ := unramifiedDescentOfGroupAxioms
    ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, G, inferInstance, hG⟩ D₀ hD₀
  obtain ⟨T, iT, f, hT, hGK, A, Z, h6, hA, e, hinj, heq, hrange, -, E, hModels⟩ := hUR
  exact ⟨D, hD, exists_special_modelHom_of_descent hG M hM D hD _ _ e hinj heq hrange E
    hModels⟩

/-- The integral torus of the model of `{g₀ · x}` in building data satisfying the group axioms,
mapped into `M` by a homomorphism of models over the identity of `G`, is a closed split torus
of `M` with maximal split generic fibre, and every point of `G(F)` centralizing `Int(g₀) ∘ i`
centralizes its generic fibre. -/
theorem exists_integralTorus_of_modelHom [IsAffineHom G.X.hom] (M : IntegralModel ↥𝒪[F] F G)
    (D : KPBuildingDatum G) (hD : D.SatisfiesGroupAxioms) (x : D.base.Apartment)
    (g₀ : rationalPoints G)
    (φ : (D.models.model (BuildingModelIndex.ofApartment g₀ {x}
      (Set.singleton_nonempty x) (isBoundedSubset_singleton D x))).full.Hom M (𝟙 G)) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))) (j₀ : T.toGrp ⟶ M.group),
      IsSplitTorus T.toGrp ∧ IsClosedSubgroup j₀ ∧
      IsMaximalSplitTorus (M.genericTorusMap T j₀) ∧
      ∀ c ∈ centralizerPoints (D.base.i ≫ (G.innerIso g₀).hom),
        c ∈ centralizerPoints (M.genericTorusMap T j₀) := by
  let Ω := BuildingModelIndex.ofApartment g₀ {x} (Set.singleton_nonempty x)
    (isBoundedSubset_singleton D x)
  let τ := D.models.torus Ω g₀ {x} rfl
  have hτ : τ.SatisfiesTorusClause := hD.bruhatTitsGroupSchemes.torus_clause Ω g₀ {x} rfl
  let j₀ : τ.torus.toGrp ⟶ M.group :=
    τ.inclusion ≫ (D.models.model Ω).inclusion.hom ≫ φ.hom
  have hgen : M.genericTorusMap τ.torus j₀ =
      τ.genericIso.hom ≫ D.base.i ≫ (G.innerIso g₀).hom := by
    have h1 := τ.generic_comm
    have h2 := (D.models.model Ω).inclusion.generic_comm
    have h3 := φ.generic_comm
    simp only [Category.comp_id] at h2 h3
    change (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map
        (τ.inclusion ≫ (D.models.model Ω).inclusion.hom ≫ φ.hom) ≫ M.genericIso.hom = _
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, h3, h2, h1]
  have hmax : IsMaximalSplitTorus (M.genericTorusMap τ.torus j₀) := by
    rw [hgen]
    exact IsMaximalSplitTorus.iso_comp
      (T' := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj τ.torus)
      τ.genericIso (D.base.isMaximalSplitTorus.comp_iso (G.innerIso g₀))
  refine ⟨τ.torus, j₀, hτ.1.1,
    IntegralModel.isClosedSubgroup_of_split_generic M τ.torus hτ.1.1 j₀ hmax.1.2, hmax,
    fun c hc => ?_⟩
  rw [hgen]
  exact mem_centralizerPoints_comp
    (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj τ.torus)
    τ.genericIso.hom hc

end Datum

section Assembly

/-- The centralizer factorization for a maximal split torus of a model with connected reductive
special fibre implies the Cartan decomposition `G(F) = K · i(S(F)) · K` at `K = M(𝒪[F])`. -/
theorem hyperspecialModelTorusCartan_of_centralizer
    (hZ : IntegralModel.HyperspecialModelTorusCentralizerStatement.{u}) :
    HyperspecialModelTorusCartanStatement.{u} := by
  intro F _ _ _ _ G hG M hM S hS j hj hjk hjF g
  let : IsAffineHom G.X.hom := hG.isAffineHom
  obtain ⟨D, hD, x, g₀, hx, hK, ⟨φ⟩⟩ := exists_datum_special_modelHom hG M hM
  obtain ⟨T, j₀, hT, hj₀, hj₀F, hZj₀⟩ := exists_integralTorus_of_modelHom M D hD x g₀ φ
  obtain ⟨k₀, hk₀, hconj⟩ :=
    exists_integralPoint_conj_centralizerPoints M hG hM hS hT hj hj₀ hjF hj₀F
  obtain ⟨k₁, hk₁, c, hc, k₂, hk₂, rfl⟩ :=
    exists_compactStabilizer_centralizer_compactStabilizer D hD x hx g₀ g
  rw [← hK] at hk₁ hk₂
  obtain ⟨k, hk, s, hs⟩ := hZ F G hG M hM S hS j hj hjk hjF _ (hconj c (hZj₀ c hc))
  refine ⟨k₁ * k₀ * k, M.integralPoints.mul_mem (M.integralPoints.mul_mem hk₁ hk₀) hk,
    k₀⁻¹ * k₂, M.integralPoints.mul_mem (M.integralPoints.inv_mem hk₀) hk₂, s, ?_⟩
  calc k₁ * c * k₂ = k₁ * k₀ * (k₀⁻¹ * c * k₀) * (k₀⁻¹ * k₂) := by group
    _ = _ := by rw [hs]; group

end Assembly

end Langlands.BruhatTits.Cartan
