import Langlands.Covering.KazhdanPatterson.KPTemperedRay
import Langlands.Representation.Exponents.CasselmanNecessity
import Langlands.Representation.Exponents.TemperedChamber
import Langlands.Representation.Exponents.ArbitraryParabolicTempered
import Langlands.GroupScheme.Rational.ParabolicRootPresentationProof

/-! # Analytic temperedness implies the normalized Jacquet cone condition -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Filter Topology TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.DynamicUnipotentContainment

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme RealTorusSpace ParabolicRootPresentation RationalPointFamily

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance analyticNecessityPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]

/-- The point on the defining cocharacter is itself a contraction for a
cofinal family of Iwahori decompositions. -/
theorem cocharPoint_oppositeBasis (hG : IsConnectedReductive G)
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (t : kˣ) (ht : Tendsto (fun n : ℕ => (t : k) ^ n) atTop (𝓝 0)) :
    Jacquet.HasOppositeIwahoriContractionBasis
      ((Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)))
      ((Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)))
      ((Dynamic.unipotent (Dynamic.inverseCocharacter χ)).carrier (Over.mk (𝟙 _)))
      (cocharPoint χ t) := by
  have := hG.smooth
  have := hG.isSeparated
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  refine Jacquet.hasOppositeIwahoriContractionBasis_of_contraction
    (isClosed_unipotentPoints (Dynamic.inverseCocharacter χ))
    (isClosed_unipotentPoints χ) (cocharPoint_mem_centralizer χ t)
    (fun m hm => (commute_cocharPoint χ hm t).eq) ?_ ?_
    (dynamic_opposite_factorization_unique χ) ?_
    (eventually_cocharPoint_pow_conj_mem_ambient χ t ht) ?_
  · rw [← Dynamic.centralizer_inverseCocharacter χ]
    exact Dynamic.centralizer_le_normalizer_unipotent _ _
  · exact Dynamic.centralizer_le_normalizer_unipotent _ _
  · have htop : (analyticNecessityPointTopology : TopologicalSpace (rationalPoints G)) =
        rationalSchemeTopology k G.X := rationalPointTopology_eq_rationalSchemeTopology k G.X
    rw [htop]
    exact Dynamic.opposite_cell_mem_nhds_one k G χ
  · intro C hC hCO W hW
    have h := eventually_cocharPoint_pow_conj_mem_ambient (Dynamic.inverseCocharacter χ)
      t ht C hC hCO W hW
    simpa only [cocharPoint_inverseCocharacter, inv_pow, inv_inv] using h

variable [MeasurableSpace (rationalPoints G ⧸ Subgroup.center (rationalPoints G))]
  [BorelSpace (rationalPoints G ⧸ Subgroup.center (rationalPoints G))]
  (haar : MeasureTheory.Measure (rationalPoints G ⧸ Subgroup.center (rationalPoints G)))
  [haar.IsHaarMeasure]

/-- Modulus bound for a generalized exponent at a dynamic contracting point. -/
theorem norm_le_one_of_tempered_dynamic_of_eq (hG : IsConnectedReductive G)
    (χd : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (π : SmoothRep.{0, u, v} ℂ (rationalPoints G))
    (htemp : IsTemperedModCenter π.representation haar)
    (N L : Subgroup (rationalPoints G)) (hN : IsClosed (N : Set (rationalPoints G)))
    (hLN : L ≤ Subgroup.normalizer (N : Set (rationalPoints G)))
    (eN : N = (Dynamic.unipotent χd).carrier (Over.mk (𝟙 _)))
    (eL : L = (Dynamic.centralizer χd).carrier (Over.mk (𝟙 _)))
    {B : Type u} [Group B] (incl : B →* L) (hι : ∀ s, incl s ∈ Subgroup.center L)
    (χB : B →* ℂˣ)
    (hχB : IsGeneralizedEigencharacter
      (((normalizedJacquetFunctor N L hN hLN).obj π).representation.comp incl) χB)
    (a0 : B) (t : kˣ) (ht : Tendsto (fun n : ℕ => (t : k) ^ n) atTop (𝓝 0))
    (ha0 : ((incl a0 : L) : rationalPoints G) = cocharPoint χd t) :
    ‖(χB a0 : ℂ)‖ ≤ 1 := by
  subst eN eL
  have := hG.smooth
  have := hG.isSeparated
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : T2Space (rationalPoints G) := rationalPoint_t2Space k G
  let N := (Dynamic.unipotent χd).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  let M := (Dynamic.centralizer χd).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  let O := (Dynamic.unipotent (Dynamic.inverseCocharacter χd)).carrier
    (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  have hMO : M ≤ Subgroup.normalizer (O : Set (rationalPoints G)) := by
    have h := Dynamic.centralizer_le_normalizer_unipotent (Dynamic.inverseCocharacter χd)
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))
    rwa [Dynamic.centralizer_inverseCocharacter χd] at h
  have hZ : Subgroup.center (rationalPoints G) ≤ M := by
    intro z hz
    rw [← (rationalCenterComparison k G hG : schemeCenterPoints G = _)] at hz
    exact SubgroupFunctor.le_def.mp (center_le_dynamicCentralizer χd) _ hz
  let eta := HaarModulus.closedInverseHalfCharacter N hN M hLN
  let e := normalizedJacquetOrdinaryEquiv N M hN hLN π
  let eι : Representation.Equiv
      (((normalizedJacquetFunctor N M hN hLN).obj π).representation.comp incl)
        ((Jacquet.characterTwistedAction π.representation N M hLN eta).comp incl) :=
    Representation.Equiv.mk e.toLinearEquiv (fun s => e.isIntertwining' (incl s))
  have hχ' := (isGeneralizedEigencharacter_iff_of_equiv eι χB).mp hχB
  obtain ⟨d, v, hv0, hvd⟩ := (isGeneralizedEigencharacter_iff _ χB).mp hχ'
  let z : Subgroup.center M := ⟨incl a0, hι a0⟩
  let F := Jacquet.characterTwistedAction π.representation N M hLN eta z.val
  obtain ⟨w, hw, -, he, -⟩ := Jacquet.exists_common_eigenvector F F (Commute.refl F) ⊤
    (fun _ _ => trivial) (fun _ _ => trivial) (χB a0 : ℂ) (χB a0 : ℂ) d v hv0
    (Submodule.mem_top) (hvd a0) (hvd a0)
  refine Jacquet.norm_le_one_of_tempered_weakContraction haar π.representation htemp
    N M O hN hLN hMO (dynamic_opposite_factorization_unique χd) hZ z ?_ _ w hw he
  intro L
  obtain ⟨W, hW, hWL⟩ := isOpen_induced_iff.mp L.isOpen
  have h1 : (1 : rationalPoints G) ∈ W := by
    have h : (1 : M) ∈ (Subtype.val : M → rationalPoints G) ⁻¹' W := by
      rw [hWL]
      exact L.one_mem
    exact h
  obtain ⟨K, hK, hKW, hKg, -⟩ := cocharPoint_oppositeBasis hG χd t ht W hW h1
  rw [← ha0] at hKg
  refine ⟨K, hK, ?_, hKg.isWeakIwahoriContraction, z, hKg⟩
  intro m hm
  change m ∈ (L : Set M)
  rw [← hWL]
  exact hKW hm

/-- The analytic condition controls the real part of every normalized exponent
for every compatible presentation of each represented parabolic. -/
theorem isNormalizedExponentTempered_of_tempered (hG : IsConnectedReductive G)
    (π : SmoothRep.{0, u, v} ℂ (rationalPoints G))
    (htemp : IsTemperedModCenter π.representation haar) :
    IsNormalizedExponentTempered hG π := by
  have := hG.smooth
  refine ⟨htemp.1, ?_⟩
  intro P M A p l a hp hl ha
  refine ⟨parabolicRootPresentationExistence k G hG P M A p l a hp hl ha, ?_⟩
  intro pres U r hr hmul χ hχ
  have := ha.isAffine
  let := RationalPointFamily.splitComponentPointTopology ha
  let hA := ha.isCentralSplitTorus.1.1
  apply (pres.mem_nonnegCone_iff_standardPairing hG _).mpr
  intro m hm
  let χd := CommGroupScheme.groupHom (cocharacterMapInt pres.data.f m) ≫ pres.data.i
  obtain ⟨hP, hL, -⟩ := (standardCocharacter k G hG _ pres.data.i
    pres.isCompatible.maximalSplit _ pres.isCompatible.generic _
    pres.isCompatible.subset_simpleRoots).2 _ hm
  have eN : pointImage (r ≫ p) = (Dynamic.unipotent χd).carrier (Over.mk (𝟙 _)) :=
    pointImage_radical_eq_dynamic dynamicGeometricUnipotentRadical hG χd hp
      (pres.isCompatible.parabolic_eq.trans hP) hr
  have eL : pointImage (l ≫ p) = (Dynamic.centralizer χd).carrier (Over.mk (𝟙 _)) :=
    congrArg (fun F : SubgroupFunctor G => F.carrier (Over.mk (𝟙 _)))
      (pres.isCompatible.levi_eq.trans hL)
  have hχB := (isNormalizedJacquetExponent_iff p l r hp hl hr hmul ha π χ).mp hχ
  let ϖ := SplitTorusValuation.uniformizerUnit k
  let b := CocharacterUniformizer.latticeSection k A (Multiplicative.ofAdd m)
  have hb : (splitComponentPointsMap (l ≫ p) a b : rationalPoints G) = cocharPoint χd ϖ := by
    change (splitComponentPointsMap (l ≫ p) a
      (CocharacterUniformizer.cocharacterPoints k A m ϖ) : rationalPoints G) = _
    rw [splitComponentPointsMap_cocharacterPoints, ← pres.isCompatible.factor_comp]
    rfl
  have hle := norm_le_one_of_tempered_dynamic_of_eq haar hG χd π htemp
    (pointImage (r ≫ p)) (pointImage (l ≫ p)) _ _ eN eL (splitComponentPointsMap (l ≫ p) a)
    (splitComponentPointsMap_mem_center (l ≫ p) ha) χ hχB b ϖ
    (SplitTorusValuation.tendsto_uniformizerUnit_pow_zero k) hb
  have hval : (Plancherel.SplitTorus.valuation hA b).toAdd = (1 : ℝ) ⊗ₜ[ℤ] m :=
    Plancherel.SplitTorus.valuation_latticeSection hA m
  rw [Plancherel.SplitTorus.norm_eq_rpow_normalizedRealPart hA χ hχ.1, hval] at hle
  have hq : (1 : ℝ) < (LocalField.residueCardinality k : ℝ) := by
    exact_mod_cast LocalField.residueCardinality_gt_one k
  rw [latticePair_apply]
  by_contra! hneg
  exact (not_lt.mpr hle) (Real.one_lt_rpow hq (neg_pos.mpr hneg))

end Langlands.Aubert.General.RepresentedParabolic
