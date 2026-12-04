import Langlands.Geometry.Building.Admissible.DescentApartment
import Langlands.Geometry.Building.Admissible.DescentFixedPoint
import Langlands.Geometry.Building.Admissible.DescentUnramifiedConjugation
import Langlands.Geometry.Building.Admissible.DescentStatement
import Langlands.Geometry.Building.Admissible.UnramifiedEmbeddingMetricProof
import Langlands.Geometry.Building.Admissible.UnramifiedEmbeddingMetricStatement
import Langlands.Geometry.Building.UnramifiedBuildingMetricReduction
import Langlands.Geometry.Building.IntegerValuationRetractionDistance
import Langlands.GroupScheme.Rational.CharacterLatticeProof
import Langlands.GroupScheme.Rational.SplitComponentProof

/-!
# Descent of admissible embeddings from the maximal unramified extension

This module proves KP Corollary 14.7.3 (`AdmissibleEmbeddingDescentStatement`) from the metric
on admissible maps over `K = F^ur` (KP Proposition 14.7.1, `UnramifiedEmbeddingMetricStatement`).
For one pair of building data over `K` obtained by unramified descent,
`UnramifiedBuildingDescent.exists_admissible_of_unramifiedData` puts the product metric of KP
§4.3.5 on the target building, finds an admissible map over `K` fixed by the coefficient action
of `Gal(K/F)` (KP Corollary 1.1.19), and restricts it to the buildings over `F`.
`admissibleEmbeddingDescent_of_metric` derives the corollary from the metric statement, and
`admissibleEmbeddingDescent` discharges that statement with `unramifiedEmbeddingMetric`.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

private instance descentProofAffineHom {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged k K G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap k K))
  infer_instance

namespace UnramifiedBuildingDescent

open scoped Uniformity in
/-- A metric on a set of maps `X → Y` whose distance is the distance of the values at every
point of the nonempty type `X` defines the uniform structure of pointwise convergence. So
completeness for pointwise convergence is completeness for the metric. -/
theorem completeSpace_of_dist_eq_eval {X Y : Type*} [MetricSpace Y] {P : (X → Y) → Prop}
    (x₀ : X) (m : MetricSpace {f : X → Y // P f})
    (heval : ∀ (f g : {f : X → Y // P f}) (x : X),
      @dist _ m.toPseudoMetricSpace.toDist f g = dist (f.val x) (g.val x))
    (hc : CompleteSpace {f : X → Y // P f}) :
    @CompleteSpace {f : X → Y // P f} m.toPseudoMetricSpace.toUniformSpace := by
  have : Nonempty X := ⟨x₀⟩
  have hu : m.toPseudoMetricSpace.toUniformSpace = instUniformSpaceSubtype := by
    apply UniformSpace.ext
    rw [uniformity_subtype, Pi.uniformity, Filter.comap_iInf]
    simp_rw [Filter.comap_comap]
    have hx : ∀ x : X, Filter.comap ((fun a : (X → Y) × (X → Y) => (a.1 x, a.2 x)) ∘
        fun q : {f // P f} × {f // P f} => (q.1.1, q.2.1)) (𝓤 Y) =
        @uniformity _ m.toPseudoMetricSpace.toUniformSpace := by
      intro x
      have h1 := (Metric.uniformity_basis_dist (α := Y)).comap
        ((fun a : (X → Y) × (X → Y) => (a.1 x, a.2 x)) ∘
          fun q : {f // P f} × {f // P f} => (q.1.1, q.2.1))
      have h2 := @Metric.uniformity_basis_dist {f // P f} m.toPseudoMetricSpace
      have hs : ∀ ε : ℝ, ((fun a : (X → Y) × (X → Y) => (a.1 x, a.2 x)) ∘
          fun q : {f // P f} × {f // P f} => (q.1.1, q.2.1)) ⁻¹' {p | dist p.1 p.2 < ε} =
          {p | @dist _ m.toPseudoMetricSpace.toDist p.1 p.2 < ε} := by
        intro ε
        ext p
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, heval p.1 p.2 x]
      simp only [hs] at h1
      exact h1.eq_of_same_basis h2
    simp_rw [hx]
    exact iInf_const.symm
  rw [hu]
  exact hc


variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (iT : T.toGrp ⟶ G)
  (hGK : IsConnectedReductive (baseChanged F (inertiaFixedField F) G))
  (hiT : IsMaximalSplitTorus
    (T := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
    ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT))
  [Mono ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT).hom.hom.left]
  {D : KPApartmentData
    (S := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
    ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT)
    (IntegerValuation.order (MaximalUnramified.valuation F))}
  (C : CentralizerDatum
    (S := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T)
    ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT))
  (h6 : IntegerValuation.IsOmegaCompatible (MaximalUnramified.valuation F) D C)
  (hD : KPApartmentData.GaloisStable F (inertiaFixedField F) iT D)
  {T' : CommGroupScheme (Spec (CommRingCat.of F))} (iT' : T'.toGrp ⟶ H)
  (hHK : IsConnectedReductive (baseChanged F (inertiaFixedField F) H))
  (hiT' : IsMaximalSplitTorus
    (T := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T')
    ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT'))
  [Mono ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT').hom.hom.left]
  {D' : KPApartmentData
    (S := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T')
    ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT')
    (IntegerValuation.order (MaximalUnramified.valuation F))}
  (C' : CentralizerDatum
    (S := (CommGroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T')
    ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map iT'))
  (h6' : IntegerValuation.IsOmegaCompatible (MaximalUnramified.valuation F) D' C')
  (hD' : KPApartmentData.GaloisStable F (inertiaFixedField F) iT' D')

set_option maxHeartbeats 1600000 in
/-- The coefficient action on the unramified building preserves the invariant root
distance. -/
theorem invariantRootDistance_coefficientConjugation
    (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    (y z : (buildingData iT hGK hiT D C h6).ReducedBuilding) :
    (buildingData iT hGK hiT D C h6).invariantRootDistance
        ((coefficientConjugation iT hGK hiT C h6 hD).reduced σ y)
        ((coefficientConjugation iT hGK hiT C h6 hD).reduced σ z) =
      (buildingData iT hGK hiT D C h6).invariantRootDistance y z := by
  obtain ⟨g, a, c, ha, hc⟩ :=
    MaximalUnramified.commonApartments F _ (buildingData iT hGK hiT D C h6) y z
  change g • (buildingData iT hGK hiT D C h6).apartmentMap a = y at ha
  change g • (buildingData iT hGK hiT D C h6).apartmentMap c = z at hc
  subst ha hc
  rw [coefficientConjugation_reduced, MaximalUnramified.SemilinearApartmentData.action_smul,
    MaximalUnramified.SemilinearApartmentData.action_smul,
    MaximalUnramified.SemilinearApartmentData.action_apartmentMap,
    MaximalUnramified.SemilinearApartmentData.action_apartmentMap,
    MaximalUnramified.BuildingData.invariantRootDistance_smul_apartmentMap,
    MaximalUnramified.BuildingData.invariantRootDistance_smul_apartmentMap]
  exact KPApartmentData.rootDistance_galoisAction F (inertiaFixedField F) iT D hD σ a c

set_option maxHeartbeats 1600000 in
/-- Coefficient conjugation preserves admissibility of maps between unramified buildings of
groups defined over `F`. -/
theorem isAdmissibleEnlargedMap_coefficientConj (f : G ⟶ H)
    {θ : (buildingData iT hGK hiT D C h6).EnlargedBuilding →
      (buildingData iT' hHK hiT' D' C' h6').EnlargedBuilding}
    (hθ : IntegerValuationBuildingData.IsAdmissibleEnlargedMap (buildingData iT hGK hiT D C h6)
      (buildingData iT' hHK hiT' D' C' h6')
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map f) θ)
    (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F) :
    IntegerValuationBuildingData.IsAdmissibleEnlargedMap (buildingData iT hGK hiT D C h6)
      (buildingData iT' hHK hiT' D' C' h6')
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map f)
      (CoefficientConjugation.conj (coefficientConjugation iT hGK hiT C h6 hD)
        (coefficientConjugation iT' hHK hiT' C' h6' hD') σ θ) :=
  CoefficientConjugation.isAdmissibleEnlargedMap_conj (coefficientConjugation iT hGK hiT C h6 hD)
    (coefficientConjugation iT' hHK hiT' C' h6' hD') (MaximalUnramified.order_galois F) f
    (by
      intro τ g h φ hsq
      exact ⟨galoisHomTransport τ φ,
        IsChartSquare.galois F (inertiaFixedField F) τ iT iT' f hsq,
        fun w => cocharacterMapReal_galoisHomTransport F (inertiaFixedField F) τ φ w⟩) hθ σ

set_option maxHeartbeats 4000000 in
/-- **Descent from one pair of unramified building data.** Let `B_G`, `B_H` be the buildings
over `K = F^ur` built from Galois-stable apartment data of special `F`-tori of `G` and `H`,
with coefficient actions, and let `e_G`, `e_H` be the equivariant embeddings of the buildings
over `F` onto the fixed loci given by unramified descent (UR 1–UR 4). If some admissible map
`B̃(G_K) → B̃(H_K)` exists, then there is an `e`-admissible map of enlarged buildings over
`F`. -/
theorem exists_admissible_of_unramifiedData
    (hmetric : UnramifiedEmbeddingMetricStatement.{u})
    (𝔅 : KPBuildingAssignment.{u}) (hValid : 𝔅.IsValid)
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (e : G ⟶ H) (he : IsClosedSubgroup e)
    (hθ₀ : ∃ θ : (buildingData iT hGK hiT D C h6).EnlargedBuilding →
        (buildingData iT' hHK hiT' D' C' h6').EnlargedBuilding,
      IntegerValuationBuildingData.IsAdmissibleEnlargedMap (buildingData iT hGK hiT D C h6)
        (buildingData iT' hHK hiT' D' C' h6')
        ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map e) θ)
    (eG : 𝔅.building F G hG → (buildingData iT hGK hiT D C h6).ReducedBuilding)
    (hEqG : ∀ (g : rationalPoints G) (x : 𝔅.building F G hG),
      eG (g • x) = rationalExtend F (inertiaFixedField F) G g • eG x)
    (hRangeG : Set.range eG = {y | ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
      (semilinearData iT hGK hiT C h6 hD).action σ y = y})
    (hApartG : (𝔅.datum F G hG).HasUnramifiedApartmentComparison
      (buildingData iT hGK hiT D C h6) (semilinearData iT hGK hiT C h6 hD) eG)
    (eH : 𝔅.building F H hH → (buildingData iT' hHK hiT' D' C' h6').ReducedBuilding)
    (heH : Function.Injective eH)
    (hEqH : ∀ (g : rationalPoints H) (x : 𝔅.building F H hH),
      eH (g • x) = rationalExtend F (inertiaFixedField F) H g • eH x)
    (hRangeH : Set.range eH = {y | ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
      (semilinearData iT' hHK hiT' C' h6' hD').action σ y = y})
    (hApartH : (𝔅.datum F H hH).HasUnramifiedApartmentComparison
      (buildingData iT' hHK hiT' D' C' h6') (semilinearData iT' hHK hiT' C' h6' hD') eH)
    (EH : UnramifiedZeroDatum F (baseChanged F (inertiaFixedField F) H))
    (hModelH : (𝔅.datum F H hH).HasUnramifiedModelComparison
      (buildingData iT' hHK hiT' D' C' h6') eH EH) :
    ∃ θ : (𝔅.buildingData F G hG).EnlargedBuilding → (𝔅.buildingData F H hH).EnlargedBuilding,
      ValuationBuildingData.IsAdmissibleEnlargedMap
        (𝔅.buildingData F G hG) (𝔅.buildingData F H hH) e θ := by
  classical
  -- The reduced metric on `B(H_K)`: the glued retraction distance, which is the invariant
  -- root distance.
  have hcommonH := MaximalUnramified.commonApartments F _ (buildingData iT' hHK hiT' D' C' h6')
  obtain ⟨dR, hsR, haptR, hretR⟩ := (buildingData iT' hHK hiT' D' C' h6').exists_retractionDistance
    (MaximalUnramified.exists_order_eq_one F)
  obtain ⟨mR, hdistR, -, -, -⟩ :=
    IntegerValuationBuildingData.exists_metric_of_retractionDistance hcommonH hsR haptR hretR
  have hdR : dR = (buildingData iT' hHK hiT' D' C' h6').invariantRootDistance :=
    (buildingData iT' hHK hiT' D' C' h6').eq_invariantRootDistance_of_invariant dR hsR haptR
  -- Euclidean coordinates on the central factor `V(A_{H_K})`.
  obtain ⟨hfree, hfin⟩ := rationalCharacterLattice (inertiaFixedField F)
    (baseChanged F (inertiaFixedField F) H) hHK
  let c0 : IntegerValuationBuildingData.EnlargedCentral (MaximalUnramified.valuation F)
      (baseChanged F (inertiaFixedField F) H) ≃ₗ[ℝ]
      (Module.Free.ChooseBasisIndex ℤ
        (rationalCharacters (baseChanged F (inertiaFixedField F) H)) → ℝ) :=
    (IntegerValuationBuildingData.EnlargedCentral.equiv _ _).trans
      ((addMonoidHomLequivInt ℝ).trans ((Module.Free.chooseBasis ℤ _).constr ℝ).symm)
  have : FiniteDimensional ℝ (IntegerValuationBuildingData.EnlargedCentral
      (MaximalUnramified.valuation F) (baseChanged F (inertiaFixedField F) H)) :=
    LinearEquiv.finiteDimensional c0.symm
  let n := Module.finrank ℝ (IntegerValuationBuildingData.EnlargedCentral
      (MaximalUnramified.valuation F) (baseChanged F (inertiaFixedField F) H))
  let coord : IntegerValuationBuildingData.EnlargedCentral (MaximalUnramified.valuation F)
      (baseChanged F (inertiaFixedField F) H) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [n])
  -- The product metric on `B̃(H_K)`.
  let : MetricSpace (buildingData iT' hHK hiT' D' C' h6').ReducedBuilding := mR
  let toE : (buildingData iT' hHK hiT' D' C' h6').EnlargedBuilding →
      WithLp 2 ((buildingData iT' hHK hiT' D' C' h6').ReducedBuilding ×
        EuclideanSpace ℝ (Fin n)) :=
    fun x => WithLp.toLp 2 (x.1, coord x.2)
  have htoE : Function.Injective toE := by
    intro x y hxy
    have h1 : x.1 = y.1 := congrArg (fun z => (WithLp.ofLp z).1) hxy
    have h2 : coord x.2 = coord y.2 := congrArg (fun z => (WithLp.ofLp z).2) hxy
    exact Prod.ext h1 (coord.injective h2)
  let mE : MetricSpace (buildingData iT' hHK hiT' D' C' h6').EnlargedBuilding :=
    MetricSpace.induced toE htoE inferInstance
  have hdistE : ∀ x y : (buildingData iT' hHK hiT' D' C' h6').EnlargedBuilding, dist x y =
      Real.sqrt ((buildingData iT' hHK hiT' D' C' h6').invariantRootDistance x.1 y.1 ^ 2 +
        dist (coord x.2) (coord y.2) ^ 2) := by
    intro x y
    refine (WithLp.prod_dist_eq_add (p := 2) (by norm_num) (toE x) (toE y)).trans ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, toE, WithLp.toLp_fst, WithLp.toLp_snd]
    rw [← Real.sqrt_eq_rpow, hdistR, hdR]
  -- The metric on admissible maps over `K` (KP Proposition 14.7.1).
  obtain ⟨A, aG, haG⟩ := (splitComponentStatement (inertiaFixedField F)
    (baseChanged F (inertiaFixedField F) G) hGK).1
  obtain ⟨-, m, hcomplete, hnpc, heval⟩ := hmetric F (baseChanged F (inertiaFixedField F) G)
    (baseChanged F (inertiaFixedField F) H)
    ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map e)
    (IsClosedSubgroup.baseChange _ he)
    (buildingData iT hGK hiT D C h6) (buildingData iT' hHK hiT' D' C' h6') A aG haG
    ⟨n, coord, hdistE⟩
  -- Coefficient-fixed points of the buildings over `K`.
  have heG : ∀ x σ, (coefficientConjugation iT hGK hiT C h6 hD).reduced σ (eG x) = eG x := by
    intro x σ
    have hx : eG x ∈ Set.range eG := Set.mem_range_self x
    rw [hRangeG] at hx
    exact hx σ
  have heH' : ∀ x σ, (coefficientConjugation iT' hHK hiT' C' h6' hD').reduced σ (eH x) =
      eH x := by
    intro x σ
    have hx : eH x ∈ Set.range eH := Set.mem_range_self x
    rw [hRangeH] at hx
    exact hx σ
  have hrangeH : ∀ y, (∀ σ, (coefficientConjugation iT' hHK hiT' C' h6' hD').reduced σ y = y) →
      y ∈ Set.range eH := by
    intro y hy
    rw [hRangeH]
    exact hy
  obtain ⟨a₀⟩ : Nonempty (𝔅.buildingData F G hG).Apartment := inferInstance
  obtain ⟨b₀⟩ : Nonempty (𝔅.buildingData F H hH).Apartment := inferInstance
  -- A coefficient-fixed admissible map over `K` (KP Corollary 1.1.19).
  obtain ⟨θ₀, hθ₀⟩ := hθ₀
  obtain ⟨θ, hθ, hfix⟩ := exists_admissible_conj_fixed (mE := m)
    (hE := completeSpace_of_dist_eq_eval (eG ((𝔅.buildingData F G hG).apartmentMap a₀), 0) m
      heval hcomplete)
    (coefficientConjugation iT hGK hiT C h6 hD) (coefficientConjugation iT' hHK hiT' C' h6' hD')
    ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map e)
    (fun θ hθ σ => isAdmissibleEnlargedMap_coefficientConj iT hGK hiT C h6 hD iT' hHK hiT' C'
      h6' hD' e hθ σ)
    (buildingData iT' hHK hiT' D' C' h6').invariantRootDistance coord coord.injective hdistE
    (invariantRootDistance_coefficientConjugation iT' hHK hiT' C' h6' hD')
    (eH ((𝔅.buildingData F H hH).apartmentMap b₀))
    (heH' ((𝔅.buildingData F H hH).apartmentMap b₀))
    (eG ((𝔅.buildingData F G hG).apartmentMap a₀), 0)
    (fun σ => by
      rw [CoefficientConjugation.enlarged_mk_zero, heG])
    (Equiv.refl _) hnpc heval hθ₀
  -- The comparison of central factors.
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hsurj : Function.Surjective
      (BruhatTits.Cartan.restrictionEvaluation (𝔅.buildingData F G hG).i) := by
    intro c
    obtain ⟨v, hv⟩ := ((𝔅.buildingData F G hG).enlargedTranslation_bijective
      (hValid F G hG).affineStructure).2 (0, (CentralFactor.dualEquiv G).symm c)
    exact ⟨v, congrArg Prod.snd hv⟩
  let ext := UnramifiedCentral.centralExtension (𝔅.buildingData F G hG).S
    (𝔅.buildingData F G hG).isMaximalSplitTorus.isSplitSubtorus.1 (𝔅.buildingData F G hG).i
    hsurj
  have hext : ∀ v : V (𝔅.buildingData F G hG).S,
      ext ((𝔅.buildingData F G hG).enlargedTranslation v).2 =
        (IntegerValuationBuildingData.EnlargedCentral.equiv _ _).symm
          (BruhatTits.Cartan.restrictionEvaluation
            (UnramifiedCentral.torusBaseChange (𝔅.buildingData F G hG).i)
            (splitCocharacterBaseChange (K := inertiaFixedField F) (𝔅.buildingData F G hG).S
              (𝔅.buildingData F G hG).isMaximalSplitTorus.isSplitSubtorus.1 v)) := by
    intro v
    change (IntegerValuationBuildingData.EnlargedCentral.equiv _ _).symm
      (UnramifiedCentral.centralComparison _ _ _ hsurj
        (BruhatTits.Cartan.restrictionEvaluation (𝔅.buildingData F G hG).i v)) = _
    rw [UnramifiedCentral.centralComparison_restrictionEvaluation]
    rfl
  -- The descended map and its admissibility.
  obtain ⟨Φ, hΦsmul, hΦ1, hΦ2⟩ := exists_descendedMap
    (coefficientConjugation iT hGK hiT C h6 hD) (coefficientConjugation iT' hHK hiT' C' h6' hD')
    (BGl := 𝔅.buildingData F G hG) (BHl := 𝔅.buildingData F H hH) e hθ.map_smul hfix
    eG heG hEqG eH heH hEqH hrangeH ext
    (fun σ c => UnramifiedCentral.centralGaloisMap_centralExtension _ _ _ hsurj σ c)
    (fun g c => UnramifiedCentral.centralExtension_smul _ _ _ hsurj g c)
  exact ⟨Φ, enlargedApartmentDescent 𝔅 hValid hG hH e (IsClosedSubgroup.mono he)
    (buildingData iT hGK hiT D C h6) (buildingData iT' hHK hiT' D' C' h6')
    (semilinearData iT hGK hiT C h6 hD) (semilinearData iT' hHK hiT' C' h6' hD')
    eG eH heH hApartG hApartH EH hModelH hθ ext hext hΦsmul hΦ1 hΦ2⟩

end UnramifiedBuildingDescent

set_option maxHeartbeats 4000000 in
/-- **KP Corollary 14.7.3**, assuming the metric on admissible maps over `F^ur` (KP
Proposition 14.7.1, `UnramifiedEmbeddingMetricStatement`). -/
theorem admissibleEmbeddingDescent_of_metric
    (hmetric : UnramifiedEmbeddingMetricStatement.{u}) :
    AdmissibleEmbeddingDescentStatement.{u} := by
  intro 𝔅 hValid hUR F _ _ _ _ G H _ _ hG hH e he hK
  obtain ⟨T, iT, f, hT, hGK, A, Z, h6, hA, hData⟩ := hUR F G hG
  obtain ⟨T', iT', f', hT', hHK, A', Z', h6', hA', hData'⟩ := hUR F H hH
  let := mono_of_isMaximalSplitTorus hT.2.2.2
  let := mono_of_isMaximalSplitTorus hT'.2.2.2
  obtain ⟨eG, -, hEqG, hRangeG, hApartG, -⟩ := hData
  obtain ⟨eH, heH, hEqH, hRangeH, hApartH, EH, hModelH⟩ := hData'
  exact UnramifiedBuildingDescent.exists_admissible_of_unramifiedData iT hGK hT.2.2.2 Z h6 hA
    iT' hHK hT'.2.2.2 Z' h6' hA' hmetric 𝔅 hValid hG hH e he (hK _ _) eG hEqG hRangeG hApartG
    eH heH hEqH hRangeH hApartH EH hModelH

/-- **KP Corollary 14.7.3.** Admissible embeddings over the maximal unramified extension descend
to admissible embeddings over `F`: the metric on admissible maps over `F^ur`
(`unramifiedEmbeddingMetric`, KP Proposition 14.7.1) discharges the hypothesis of
`admissibleEmbeddingDescent_of_metric`. -/
theorem admissibleEmbeddingDescent : AdmissibleEmbeddingDescentStatement.{u} :=
  admissibleEmbeddingDescent_of_metric unramifiedEmbeddingMetric

end Langlands.Geometry.Building
