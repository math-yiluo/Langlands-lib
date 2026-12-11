import Langlands.Covering.CentralCoverIdentityBruhatPiece
import Langlands.Covering.CentralCoverIntertwiningCompactAverage
import Langlands.Covering.CentralCoverTorusIntertwiningCompactConjugation
import Langlands.Covering.KazhdanPatterson.KPCoverBorelSourceContinuation
import Langlands.Covering.KazhdanPatterson.KPCoverTorusIntertwiningSingularities
import Langlands.Covering.KazhdanPatterson.KPStandardBorelAllTargetsContinuation
import Langlands.Covering.KazhdanPatterson.KPStandardBorelTorusContinuation
import Langlands.Global.AdelicGLMaximalCompactConjugacy

/-!
# Reduction of level-uniform torus intertwining singularities

The selected-place entire numerator gives a common root hyperplane complement
for all compact-finite sections on the adelic Kazhdan–Patterson cover.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory NumberField Topology
open Langlands.Analysis.Meromorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.AdelicBlockEisensteinGeometry Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.NormalizedTwoCocycle.Extension (projection)
open GlobalClassFieldTheory.Reciprocity
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option hygiene false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 6500000
set_option maxRecDepth 2048

namespace Langlands.KazhdanPatterson

open KTheory

attribute [local instance] trivialCoefficientAction
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

local notation "Gstd" => kpLinearScheme K r
local notation "fam" => family K r
local notation "B" => kpBorelIndex K r
local notation "PB" => StandardParabolicFamily.P fam B
local notation "MB" => StandardParabolicFamily.M fam B
local notation "pB" => StandardParabolicFamily.p fam B
local notation "lB" => StandardParabolicFamily.l fam B
local notation "UB" => StandardParabolicFamily.U fam B
local notation "iUB" => StandardParabolicFamily.iU fam B
local notation "rB" => StandardParabolicFamily.rootPresentation fam B
local notation "eB" => kpBorelParameterEquiv K r
local notation "hStd" => isIwasawaCompact_p_blockIndex K r (BlockShape.singletons r)

private local instance : LocallyOfFiniteType (Gstd).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

private local instance : IsAffine (UB).X.left :=
  isAffine_left_of_isClosedSubgroup K (iUB ≫ pB) (by unfold IsClosedSubgroup; infer_instance)

private local instance
    (I : StandardIndex K Gstd (fam).i (fam).ν) :
    Mono (CommGroupScheme.groupHom ((fam).f I)).hom.hom.left :=
  ((fam).rootPresentation I).mono_groupHom_f

private local instance : Fintype (relativeWeylGroup (fam).i) :=
  let := (fam).connectedReductive.finite_relativeWeylGroup (fam).i (fam).maximalSplit
  Fintype.ofFinite _

omit [NumberField K] in
private theorem kpBorel_permPoint_one :
    permPoint (CommRingCat.of K) (1 : Equiv.Perm (Fin r)) = 1 := by
  unfold permPoint
  rw [← map_one (pointsEquiv (Fin r) (CommRingCat.of K) _).symm]
  congr 1

private theorem kpBorel_identityIntertwining
    {E : Type v} [Group E] [TopologicalSpace E]
    {π : E →* AdelicGroupPoints K Gstd} {σ : rationalSubgroup K Gstd →* E}
    {jB : parabolicUnipotentImage K pB iUB →* E} (hjB : IsUnipotentLift π σ _ jB)
    {f : E → ℂ} (hf : IsLeftInvariantUnder (parabolicCoverSubgroup σ iUB lB jB) f)
    (lam : ComplexCharacterParameter K PB) (g : E) :
    intertwiningOperator hStd hStd π σ iUB lB iUB jB
      (kpBorelLeviWeylMap K r 1) (kpBorelLeviProjection K r)
      (permPoint (CommRingCat.of K) 1) f lam g = f g := by
  have hGeom := (fam).isUnipotentRadical B
  have hLevi := isWeylConjugation_kpBorelLeviWeylMap K r (1 : Equiv.Perm (Fin r))
  have hId : kpBorelLeviWeylMap K r 1 = 𝟙 MB := by
    let : Mono lB := (Grp.forget _).mono_of_mono_map
      ((fam).isCompatible B).levi.isClosedSubgroup.mono_overHom
    let : Mono pB := (Grp.forget _).mono_of_mono_map
      ((fam).isCompatible B).parabolic.isClosedSubgroup.mono_overHom
    apply (cancel_mono (lB ≫ pB)).mp
    simpa only [kpBorel_permPoint_one, innerIso_one_inv, Category.comp_id, Category.id_comp]
      using hLevi.comp_eq
  have hjRange := IsUnipotentLift.comp_inclusion_adelicPointsRange pB iUB hjB
  have hInv (x : AdelicSubgroupPoints.adelicPoints K Gstd (SubgroupFunctor.range (iUB ≫ pB)))
      (z : E) : f ((jB.comp (Subgroup.inclusion
        (adelicPoints_range_le_parabolicUnipotentImage K pB iUB))) x * z) = f z := by
    apply hf
    exact (le_sup_left : jB.range ≤ parabolicCoverSubgroup σ iUB lB jB) ⟨_, rfl⟩
  rw [kpBorel_permPoint_one, hId, intertwiningOperator,
    weylParameter_one_self (rB) _ (levi_comp_kpBorelLeviProjection K r), LinearMap.id_apply,
    coverIntertwiningIntegral_one iUB hjRange hStd hGeom hInv]
  rw [parameterTwist, mul_comm (f g), ← mul_assoc, IsIwasawaCompact.heightPower_neg_mul, one_mul]

/-- Entire selected-place regularization for the Kazhdan–Patterson cover with
a covolume-one measure and a faithful coefficient character. -/
def KPStarSelectedEntireAtCovolumeOneStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (m : ℕ) (c : ℤ)
    (hc : ∀ q : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker ≤
        Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K q)))
    (ρ : ∀ q : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker →* rootsOfUnity n K)
    (J : ∀ q : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K q)))
    (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
      J q = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings q))
    (s : ∀ q : KTheory.NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
    (hs : ∀ q (x : J q), (s q x).right = x.val)
    (hcoeff : ∀ q : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot ((m + 1) + 1))
      (a b : (placeCompletion K q)ˣ),
      ρ q (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ q a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection (m + 1) K))
    [∀ q, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle q).Extension]
    [∀ q, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle q).Extension]
    (hOpen : ∀ᶠ q in cofinite, IsOpen
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel q :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle q).Extension))
    (hπ : ∀ q, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle q)))
    (ε : rootsOfUnity n K →* ℂˣ) (μA : @Measure (Adeles K) (borel (Adeles K))),
    IsCovolumeOneAdeleHaar μA → Function.Injective ε →
      WeilHilbertSymbol.KPStarSelectedEntireContinuationStatement
        hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε μA

/-- The local selected-place input implies the singularities theorem for all
levels, root presentations, Weyl representatives and maximal compacts. -/
def KPCoverTorusIntertwiningSingularitiesReductionStatement : Prop :=
  KPStarSelectedEntireAtCovolumeOneStatement.{u} → KPCoverTorusIntertwiningSingularitiesStatement.{u}

theorem kpCoverTorusIntertwiningSingularitiesReduction :
    KPCoverTorusIntertwiningSingularitiesReductionStatement.{u} := by
  classical
  intro hSelected K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπloc
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  let π := kpCoverProjection D
  let σg := kpCoverRationalLift D σ
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift
    hζ c hc ρ hJ s hs hcoeff hTor
  have hcov := isFiniteCentralCovering_kpCoverProjection D hOpen hπloc
  have hsplit := isRationalLift_kpCoverRationalLift D σ hσ
  let hpowers (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  let jB := kpStandardBorelUnipotentLift D hpowers
  have hjB := isUnipotentLift_kpStandardBorelUnipotentLift D hpowers hOpen hπloc σ hσ
  intro _ P M U A _ _ p _ iU l a rootPres _ _ _ hA hT hG hU jU hjU C hC N d rho hsmooth hcalc hCmax hrho H χ hχ
  let ΓB := parabolicCoverSubgroup σg iUB lB jB
  have hStandard (H₀ : Subgroup D.cocycle.Extension) (χ₀ : H₀ →* ℂˣ)
      (hχ₀ : IsCoverTorusInducingCharacter π pB lB σg H₀ χ₀) :
      ∃ (Z₀ : {q : Fin r × Fin r // q.1 < q.2} → Set ℂ),
        (∀ q, IsClosed (Z₀ q) ∧ IsNowhereDense (Z₀ q)) ∧
        CoverTorusIntertwiningContinuationOn iUB lB rB
          (kpBorelSplitComponent_isSplitTorus (K := K) (r := r))
          (kpBorelDiagonal_isSplitTorus (K := K) (r := r)) π σg hStd rho hsmooth hcalc H₀ χ₀
          (coverCompactFiniteTorusSections hsmooth hcalc rho π ΓB hStd H₀ χ₀)
          (eB '' kpScaledPositiveRootComplement n Z₀) := by
    by_cases hr : 2 ≤ r
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
      let μA := adeleCovolumeHaar K
      have hμA : IsCovolumeOneAdeleHaar μA := isCovolumeOneAdeleHaar_adeleCovolumeHaar K
      have hInput (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε) :=
        hSelected K n hζ m c hc ρ J hJ s hs hcoeff hTor hOpen hπloc ε μA hμA hε
      obtain ⟨Z₀, hZ₀, hPerm⟩ := WeilHilbertSymbol.kpStandardBorelTorusContinuation hζ c hc ρ
        hJ s hs hcoeff hTor hOpen hπloc μA hInput hμA hr rho hsmooth hcalc hrho H₀ χ₀ hχ₀
      refine ⟨Z₀, hZ₀, kpStandardBorelAllTargetsContinuation
        (isIwasawaCompact_p_blockIndex K (m + 1) (BlockShape.singletons (m + 1)))
        jB rho hcalc hcov hsplit hjB H₀ χ₀ hχ₀ _ ?_⟩
      intro w H₁ χ₁ hχ₁ hRel
      refine hPerm w H₁ χ₁ hχ₁ (fun t t₁ ht => hRel t t₁ ?_)
      have hLift : σg (rationalInnerPoint K (kpLinearScheme K (m + 1))
          (permPoint (CommRingCat.of K) w)) = σ (permGL K w) :=
        congrArg σ (rationalSubgroupEquiv_rationalInnerPoint_permPoint K _ w)
      rwa [MulAut.conj_apply, hLift]
    · let Z₀ : {q : Fin r × Fin r // q.1 < q.2} → Set ℂ := fun _ => ∅
      refine ⟨Z₀, fun _ => ⟨isClosed_empty, isNowhereDense_empty⟩, ?_⟩
      have hDom : (eB '' kpScaledPositiveRootComplement n Z₀) = Set.univ := by
        have hFull : kpScaledPositiveRootComplement n Z₀ = Set.univ := by
          ext ν
          simp [kpScaledPositiveRootComplement, Z₀]
        rw [hFull, Set.image_univ, Set.range_eq_univ.mpr (eB).surjective]
      refine kpStandardBorelAllTargetsContinuation hStd jB rho hcalc hcov hsplit hjB
        H₀ χ₀ hχ₀ _ ?_
      intro w H₁ χ₁ hχ₁ hRel f hf
      let : Subsingleton (Fin r) := ⟨fun i j => Fin.ext (by have := i.isLt; have := j.isLt; omega)⟩
      have hw : w = 1 := Equiv.ext fun i => Subsingleton.elim _ _
      subst w
      have hSmax := kpAdelicTorusMaximalAbelian.2 K n hζ r c hc ρ J hJ s hs hcoeff hTor
      have hCentral := kpPowerCenterPreimage_commute_of_hcoeff
        hζ c hc ρ hJ s hs hcoeff
      have hH₀ := (kpCoverBorelInducingSubgroup D c σ hSmax hCentral H₀ χ₀ hχ₀).choose
      have hH₁ := (kpCoverBorelInducingSubgroup D c σ hSmax hCentral H₁ χ₁ hχ₁).choose
      have hSame : H₁ = H₀ := hH₁.trans hH₀.symm
      clear hH₀ hH₁
      subst H₁
      have hChar : χ₁ = χ₀ := by
        apply MonoidHom.ext
        intro t
        have hOne : rationalInnerPoint K Gstd
            (1 : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ (Gstd).X) = 1 :=
          Subtype.ext ((Gstd).constantPoint_one _)
        exact hRel t t (by rw [kpBorel_permPoint_one, hOne, map_one, MulAut.conj_apply,
          one_mul, inv_one, mul_one])
      subst χ₁
      let : FiniteDimensional ℂ (ComplexCharacterParameter K PB) := (eB).finiteDimensional
      refine ⟨fun _ => f, ⟨fun g => ?_, 0, fun lam _ => ?_⟩, fun _ _ => hf.1⟩
      · rw [hDom]
        exact Langlands.Global.isMeromorphicInCoordinatesOn_const (f g)
      · funext g
        exact (kpBorel_identityIntertwining hjB hf.1.1.1 lam g).symm
  suffices h : ∀ (L : Subgroup (AdelicGroupPoints K Gstd)), L = standardCompactPoints K r →
      ∀ (hL : IsIwasawaCompact p L),
      ∃ (roots : Finset (characterLattice A)) (Z : characterLattice A → Set ℂ),
        (roots : Set (characterLattice A)) ⊆ rootPres.unipotentRoots ∧
        (∀ β ∈ roots, rootPres.rootFunctional hA hT β ≠ 0 ∧ interior (closure (Z β)) = ∅) ∧
        CoverTorusIntertwiningContinuationOn iU l rootPres hA hT π σg hL rho hsmooth hcalc H χ
          (coverCompactFiniteTorusSections hsmooth hcalc rho π
            (parabolicCoverSubgroup σg iU l jU) hL H χ)
          (rootHyperplaneFamilyComplement rootPres hA hT roots Z) by
    obtain ⟨b, hb⟩ := GeneralLinearGroupPoints.adelicGLMaximalCompactConjugacy K r C hCmax
    obtain ⟨bLift, hLift⟩ := kpCoverProjection_surjective D b⁻¹
    have hCompact : C.map (MulAut.conj (π bLift)⁻¹).toMonoidHom = standardCompactPoints K r := by
      change C.map (MulAut.conj (kpCoverProjection D bLift)⁻¹).toMonoidHom = _
      rw [hLift, inv_inv]
      exact hb
    obtain ⟨roots, Z, hRoots, hZ, hCont⟩ := h _ hCompact (hC.conjInv (π bLift))
    exact ⟨roots, Z, hRoots, hZ, coverTorusIntertwiningCompactConjugation hC
      (r := rootPres) (hA := hA) (hT := hT) (rho := rho) (hcalc := hcalc)
      hG hcov jU H χ hχ _ bLift hCont⟩
  intro L hL hLCompact
  subst L
  exact kpCoverBorelSourceContinuation rootPres hA hT iU hStd hLCompact jB rho hcalc n
    hcov hsplit hjB hU jU hjU hStandard H χ hχ

end Langlands.KazhdanPatterson
