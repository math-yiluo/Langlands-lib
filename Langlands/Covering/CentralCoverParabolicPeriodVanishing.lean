import Langlands.Covering.CentralCoverNormOneQuotientMeasure
import Langlands.Covering.CentralCoverLocalFinitenessStatement
import Langlands.Global.AdelicParabolicPeriodVanishing

/-! # Vanishing of a parabolic period on a norm-one covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
open LeftCosetSpace

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "E₁" => coverNormOneSubgroup π
local notation "A₁" => normOneSubgroup F G
local notation "proj" => coverNormOneProjection π
local notation "μE" => coverNormOneHaarMeasure hπ
local notation "μA" => (Measure.haar : Measure A₁)

/-- Sum a complex-valued function over the fibre of the covering projection. -/
def coverComplexFiberSum (f : E → ℂ) (a : AdelicGroupPoints F G) : ℂ :=
  ∑ᶠ k : π.ker, f (k.val * Function.surjInv hπ.surjective a)

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsTopologicalGroup E] in
theorem coverComplexFiberSum_apply_project (f : E → ℂ) (x : E) :
    coverComplexFiberSum hπ f (π x) = ∑ᶠ k : π.ker, f (k.val * x) := by
  let s := Function.surjInv hπ.surjective
  let k₀ : π.ker := ⟨s (π x) * x⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, Function.rightInverse_surjInv hπ.surjective (π x),
      mul_inv_cancel]⟩
  have hk : s (π x) = k₀.val * x := by simp [k₀]
  change (∑ᶠ k : π.ker, f (k.val * s (π x))) = _
  rw [hk]
  simp only [← mul_assoc, ← Subgroup.coe_mul]
  exact finsum_comp_equiv (Equiv.mulRight k₀) (f := fun k : π.ker => f (k.val * x))

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem continuous_coverComplexFiberSum {f : E → ℂ} (hf : Continuous f) :
    Continuous (coverComplexFiberSum hπ f) := by
  let : Fintype π.ker := hπ.finite_ker.fintype
  have hq : IsOpenQuotientMap π := ⟨hπ.surjective, hπ.isCoveringMap.continuous, hπ.isCoveringMap.isOpenMap⟩
  rw [← hq.continuous_comp_iff]
  simp only [Function.comp_def, coverComplexFiberSum_apply_project, finsum_eq_sum_of_fintype]
  exact continuous_finsetSum _ fun _ _ => hf.comp (continuous_const.mul continuous_id)

/-- Integration of the fibre sum on a Borel region of the norm-one group
agrees with integration upstairs, with the Haar scalar and kernel cardinal
as the two positive multiplicative factors. -/
theorem integral_coverNormOne_complexFiberSum {S : Set A₁} (hS : MeasurableSet S)
    {f : E → ℂ} (hf : Continuous f) (hInt : IntegrableOn (fun x : E₁ => f x.val) (proj ⁻¹' S) μE) :
    ∃ c : ℝ≥0, 0 < c ∧
      IntegrableOn (fun x : A₁ => coverComplexFiberSum hπ f x.val) S μA ∧
      (Nat.card π.ker : ℂ) * (∫ x in proj ⁻¹' S, f x.val ∂μE) =
        (c : ℝ) • (∫ x in S, coverComplexFiberSum hπ f x.val ∂μA) := by
  let : Fintype π.ker := hπ.finite_ker.fintype
  let := hπ.t2Space
  let := locallyCompactSpace_coverNormOneSubgroup hπ
  let := isHaarMeasure_coverNormOneHaarMeasure hπ
  let m := (μE).restrict (proj ⁻¹' S)
  let baseHaar : Measure A₁ := Measure.haar
  have hpc : Continuous proj := (isCoveringMap_coverNormOneProjection hπ).continuous
  let : (Measure.map proj μE).IsHaarMeasure := Measure.isHaarMeasure_map μE proj hpc
    (surjective_coverNormOneProjection hπ)
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_coverNormOneProjection hπ)).2
  let c := Measure.haarScalarFactor (Measure.map proj μE) baseHaar
  have hc : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have hp := Measure.isMulLeftInvariant_eq_smul (Measure.map proj μE) baseHaar
  have hmp : MeasurePreserving proj μE ((c : ℝ≥0∞) • baseHaar) := ⟨hpc.measurable, hp⟩
  have hmpS := hmp.restrict_preimage hS
  let k₁ (k : π.ker) : E₁ := ⟨k.val, by
    change π k.val ∈ normOneSubgroup F G
    rw [MonoidHom.mem_ker.mp k.property]
    exact one_mem _⟩
  have hpres (k : π.ker) : MeasurePreserving (fun x : E₁ => k₁ k * x) m m := by
    have hpre : (fun x : E₁ => k₁ k * x) ⁻¹' (proj ⁻¹' S) = proj ⁻¹' S := by
      ext x
      have hk : proj (k₁ k) = 1 := Subtype.ext (MonoidHom.mem_ker.mp k.property)
      simp only [Set.mem_preimage, map_mul, hk, one_mul]
    have h := (measurePreserving_mul_left μE (k₁ k)).restrict_preimage (hS.preimage hpc.measurable)
    rwa [hpre] at h
  have hEach (k : π.ker) : Integrable (fun x : E₁ => f (k.val * x.val)) m :=
    (hpres k).integrable_comp_of_integrable hInt
  let g (x : A₁) := coverComplexFiberSum hπ f x.val
  have hg : Continuous g := (continuous_coverComplexFiberSum hπ hf).comp continuous_subtype_val
  have he (x : E₁) : g (proj x) = ∑ k : π.ker, f (k.val * x.val) := by
    change coverComplexFiberSum hπ f (π x.val) = _
    rw [coverComplexFiberSum_apply_project, finsum_eq_sum_of_fintype]
  have hgInt : Integrable (g ∘ proj) m := by
    simp only [Function.comp_def, he]
    exact integrable_finsetSum _ fun k _ => hEach k
  have hgMap : Integrable g (Measure.map proj m) :=
    (integrable_map_measure hg.aestronglyMeasurable hpc.measurable.aemeasurable).mpr hgInt
  rw [hmpS.map_eq, Measure.restrict_smul] at hgMap
  refine ⟨c, hc, (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top).mp hgMap, ?_⟩
  change _ = (c : ℝ) • ∫ x in S, g x ∂baseHaar
  calc
    _ = ∑ k : π.ker, ∫ x, f (k.val * x.val) ∂m := by
      have heach (k : π.ker) : (∫ x : E₁, f (k.val * x.val) ∂m) = ∫ x : E₁, f x.val ∂m :=
        (hpres k).integral_comp (Homeomorph.mulLeft (k₁ k)).measurableEmbedding (fun x : E₁ => f x.val)
      rw [Nat.card_eq_fintype_card]
      simp only [heach, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m]
    _ = ∫ x, g (proj x) ∂m := by
      simp only [he]
      exact (integral_finsetSum _ fun k _ => hEach k).symm
    _ = _ := by
      rw [← integral_map hpc.measurable.aemeasurable hg.aestronglyMeasurable, hmpS.map_eq,
        Measure.restrict_smul, integral_smul_measure]
      rfl

section ConstantTerm

variable {U : GroupScheme (Spec (CommRingCat.of F))} [IsAffine U.X.left]
  (j : U ⟶ G) [IsClosedImmersion j.hom.hom.left]
  (s : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E)

/-- Summing over the finite central kernel carries a vanishing covering
constant term to a vanishing linear constant term. -/
theorem subgroupConstantTerm_coverComplexFiberSum_eq_zero
    [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range j))]
    (hs : Continuous s) (hproj : ∀ u, π (s u) = u.val) {f : E → ℂ} (hf : Continuous f)
    (hInv : ∀ δ : AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range j),
      ∀ x, f (s δ.val * x) = f x) (hzero : coverSubgroupConstantTerm j s f = 0) :
    subgroupConstantTerm F j (coverComplexFiberSum hπ f) = 0 := by
  let : Fintype π.ker := hπ.finite_ker.fintype
  let Uₐ := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)
  let Δ := AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range j)
  let X := AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range j)
  let : IsClosed (Uₐ : Set (AdelicGroupPoints F G)) := isClosed_adelicPoints_range F G j
  let : BorelSpace X := rationalQuotientBorelSpace F G (SubgroupFunctor.range j)
  let radicalMeasure := normalizedRationalQuotientHaarMeasure F G (SubgroupFunctor.range j)
  let : IsProbabilityMeasure radicalMeasure :=
    normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G (SubgroupFunctor.range j)
  funext y
  obtain ⟨x, rfl⟩ := hπ.surjective y
  have hI (e : E) : Integrable (fun y : X => f (s y.out * e)) radicalMeasure := by
    let L : X → ℂ := LeftCosetSpace.lift Δ (fun u : Uₐ => f (s u * e)) (by
      intro δ u
      rw [map_mul, mul_assoc, hInv δ])
    have hLc : Continuous L := (LeftCosetSpace.continuous_iff Δ).mpr
      (hf.comp (hs.mul continuous_const))
    have he (y : X) : L y = f (s y.out * e) := (congrArg L (Quotient.out_eq y)).symm
    exact (hLc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
      (Filter.Eventually.of_forall he)
  have he (y : X) : coverComplexFiberSum hπ f ((y.out : Uₐ).val * π x) =
      ∑ k : π.ker, f (s (y.out : Uₐ) * (k.val * x)) := by
    rw [← hproj, ← map_mul, coverComplexFiberSum_apply_project, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, (Subgroup.mem_center_iff.mp (hπ.ker_le_center k.property) (s y.out)).symm, mul_assoc]
  change (∫ y : X, coverComplexFiberSum hπ f ((y.out : Uₐ).val * π x) ∂radicalMeasure) = 0
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ => hI (k.val * x))]
  refine Finset.sum_eq_zero fun k _ => ?_
  exact congrFun hzero (k.val * x)

end ConstantTerm

section Parabolic

variable {P L U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine U.X.left] [LocallyOfFiniteType U.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine L.X.left] [LocallyOfFiniteType L.X.hom]
  (p : P ⟶ G) (l : L ⟶ P) (iU : U ⟶ P)
  [IsClosedImmersion p.hom.hom.left] [IsClosedImmersion (iU ≫ p).hom.hom.left]
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)
  (jU : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iU ≫ p)) →* E)
  (hjU : IsUnipotentLift π σ _ jU)

local notation "D" => LeftCosetSpace.fundamentalDomain (parabolicRationalNormOneSubgroup p)
  (isDiscrete_parabolicRationalNormOneSubgroup p)

/-- The period over the preimage of a parabolic rational fundamental domain
vanishes for a continuous lifted parabolic-rational-invariant function with
vanishing covering radical constant term. -/
def CoverParabolicPeriodVanishingStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹LocallyOfFiniteType U.X.hom›;
  have := ‹IsTopologicalGroup E›
  have := hσ
  have := hjU
  LeviSubgroup.IsGeometricUnipotentRadical iU →
    IsIso (subgroupMultiplication l iU) →
    IsFiniteMeasure (normOneRationalQuotientHaarMeasure F G) →
    IsFiniteMeasure (normOneRationalQuotientHaarMeasure F P) →
    IsFiniteMeasure (normOneRationalQuotientHaarMeasure F L) →
    ∀ f : E → ℂ, Continuous f →
      (∀ r : AdelicGroupPoints.rationalSubgroup F G, r.val ∈ rationalImage F p →
        ∀ x, f (σ r * x) = f x) →
      IntegrableOn (fun x : E₁ => f x.val) (proj ⁻¹' D) μE →
      coverSubgroupConstantTerm (iU ≫ p) jU f = 0 →
      ∫ x in proj ⁻¹' D, f x.val ∂μE = 0

theorem coverParabolicPeriodVanishing : CoverParabolicPeriodVanishingStatement hπ p l iU hσ jU hjU := by
  intro hU hsplit hGfin hPfin hLfin f hf hInv hInt hzero
  have hD := LeftCosetSpace.measurableSet_fundamentalDomain (parabolicRationalNormOneSubgroup p)
    (isDiscrete_parabolicRationalNormOneSubgroup p)
  obtain ⟨c, _, hgInt, hI⟩ := integral_coverNormOne_complexFiberSum hπ hD hf hInt
  let g := coverComplexFiberSum hπ f
  have hg := continuous_coverComplexFiberSum hπ hf
  have hgInv : Langlands.Automorphic.GroupSchemeFunctions.IsLeftInvariantUnder F G (rationalImage F p) g := by
    intro r hr y
    obtain ⟨x, rfl⟩ := hπ.surjective y
    let r₀ : AdelicGroupPoints.rationalSubgroup F G := ⟨r, rationalImage_le_rationalSubgroup p hr⟩
    rw [← show π (σ r₀ * x) = r * π x by rw [map_mul, hσ]]
    simp only [g, coverComplexFiberSum_apply_project]
    refine finsum_congr fun k => ?_
    rw [← mul_assoc, (Subgroup.mem_center_iff.mp (hπ.ker_le_center k.property) (σ r₀)).symm, mul_assoc,
      hInv r₀ hr]
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range (iU ≫ p))) :=
    compactSpace_rationalQuotient_range_unipotent F (iU ≫ p) hU.1.smooth hU.1.connectedSpace hU.1.isUnipotent
  have hgCT : subgroupConstantTerm F (iU ≫ p) g = 0 := by
    apply subgroupConstantTerm_coverComplexFiberSum_eq_zero hπ (iU ≫ p) jU hjU.continuous hjU.lift hf
    · intro δ x
      have hδ := (mem_rationalSubgroup_range_iff (iU ≫ p) δ.val).mp δ.property
      have hδp := rationalImage_comp_le iU p hδ
      have hδG := rationalImage_le_rationalSubgroup p hδp
      rw [hjU.rational δ.val hδG]
      exact hInv ⟨δ.val.val, hδG⟩ hδp x
    · exact hzero
  have hLinear := adelicParabolicPeriodVanishing p l iU hU hsplit hGfin hPfin hLfin g hg hgInv hgInt hgCT
  rw [hLinear, smul_zero] at hI
  have : Finite π.ker := hπ.finite_ker.to_subtype
  exact (mul_eq_zero.mp hI).resolve_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

end Parabolic

end Langlands.Covering.CentralCover
