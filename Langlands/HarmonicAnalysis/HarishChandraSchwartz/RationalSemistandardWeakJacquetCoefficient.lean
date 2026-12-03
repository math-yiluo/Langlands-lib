import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardUnitaryJacquetComparison
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardContractingWeakPart
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegralReduction
import Langlands.Representation.Jacquet.DynamicNormalizedJacquetCoefficient
import Langlands.Representation.Smooth.Factorization.MultiplicityDefinitions
import Langlands.Representation.Smooth.Admissibility.Extension
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRegularization

/-! # The dynamic weak constant term as a unitary Jacquet coefficient -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Aubert.General Langlands.Plancherel
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.DynamicUnipotentContainment Langlands.Jacquet

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

open Langlands.Aubert.General.RepresentedParabolic

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalInducedNonarchimedean modelAffine modelTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}

set_option hygiene false in
local notation "J" q:max => normalizedJacquetFunctor (radical q) (levi q) (isClosed_radical q)
  (decomposition q).levi_le_normalizer

variable {q : SemistandardSpectralIndex i}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {a : A.toGrp ⟶ (chosenLeviModel q).scheme} (ha : IsSplitComponent a)

/-- The selected unitary Jacquet part with its inherited smoothness. -/
abbrev literalUnitaryJacquetSmoothRep (π : SmoothRep.{0, u, uV} ℂ (rationalPoints G)) :
    SmoothRep.{0, u, uV} ℂ (levi q) :=
  SmoothRep.of (literalUnitaryJacquetPart q ha π).toRepresentation
    (isSmooth_subrepresentation ((J q).obj π).isSmooth _)

private theorem weakPart_zpowersHom_comp_subgroupCongr {H : Type*} [Group H]
    {M M' : Subgroup H} (e : M = M') (z : M) (g : M' → ℂ) :
    weakPart (zpowersHom M' (MulEquiv.subgroupCongr e z)) g ∘ MulEquiv.subgroupCongr e =
      weakPart (zpowersHom M z) (g ∘ MulEquiv.subgroupCongr e) := by
  cases e
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- The literal and dynamic Levi point subgroups of a presentation coincide. -/
theorem CocharacterPresentation.levi_eq_dynamicLeviPoints (rq : CocharacterPresentation hG q) :
    levi q = dynamicLeviPoints rq.hom :=
  congrArg SubgroupFunctor.rationalPointSubgroup rq.levi_eq.symm

set_option maxHeartbeats 3200000 in
/-- For a normalized-exponent tempered representation, taking the weak part
of the dynamic constant term gives a coefficient of the selected unitary
Jacquet action of the literal Levi. -/
theorem weakDynamicConstantTerm_mem_coefficientFunctionSpace_unitaryJacquet
    (rq : CocharacterPresentation hG q)
    (π : SmoothRep.{0, u, uV} ℂ (rationalPoints G)) (htemp : IsNormalizedExponentTempered hG π)
    (t : Fˣ) (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0))
    {f : rationalPoints G → ℂ} (hf : f ∈ coefficientFunctionSpace π) :
    (weakPart (zpowersHom _ (dynamicCocharPoint rq.hom t)) (dynamicConstantTerm rq.hom t f) ∘
        MulEquiv.subgroupCongr rq.levi_eq_dynamicLeviPoints) ∈
      coefficientFunctionSpace (literalUnitaryJacquetSmoothRep ha π) := by
  have := hG.smooth
  let m := chosenLeviModel q
  have : LocallyCompactSpace (levi q) :=
    (isClosed_rationalPoint_subgroup F q.levi m.inclusion m.represents m.closed).locallyCompactSpace
  have eU : unipotentPoints rq.hom = radical q :=
    congrArg SubgroupFunctor.rationalPointSubgroup rq.radical_eq
  let eL := rq.levi_eq_dynamicLeviPoints
  let B := (J q).obj π
  have hB : B.IsAdmissible := by
    have hbasis := (hasOppositeIwahoriContractionBasis_cocharPoint rq.hom t ht)
      |>.hasIwahoriContractionBasis
    rw [eU, ← rq.levi_eq_dynamicLeviPoints] at hbasis
    exact isAdmissible_normalizedJacquetFunctor_obj_of_iwahoriContraction
      (radical q) (levi q) _ (isClosed_radical q) (decomposition q).levi_le_normalizer
      hbasis π htemp.isAdmissible
  have hrep : (Dynamic.centralizer rq.hom).IsRepresentedBy m.inclusion := by
    rw [rq.levi_eq]
    exact m.represents
  obtain ⟨c, hc⟩ := ha.exists_cocharacter_factor_of_dynamicCentralizer rq.hom hrep
  let cₜ := CocharacterUniformizer.cocharacterPoints F A c t
  let j := literalSplitComponentHom q a
  let z := j cₜ
  have hz : MulEquiv.subgroupCongr eL z = dynamicCocharPoint rq.hom t := by
    apply Subtype.ext
    have h := splitComponentPointsMap_cocharacterPoints (𝟙 G) m.inclusion a c t
    rw [Category.comp_id, hc] at h
    exact h
  have hg := dynamicConstantTerm_comp_subgroupCongr_mem_coefficientFunctionSpace
    rq.hom t ht π htemp.isAdmissible (isClosed_radical q) (decomposition q).levi_le_normalizer
    eU eL hf
  rw [← hz, weakPart_zpowersHom_comp_subgroupCongr]
  let U := literalUnitaryJacquetPart q ha π
  let Bᵤ := literalUnitaryJacquetSmoothRep ha π
  change weakPart (zpowersHom _ z) (dynamicConstantTerm rq.hom t f ∘
    MulEquiv.subgroupCongr eL) ∈ coefficientFunctionSpace Bᵤ
  let k := zpowersHom (levi q) z
  have hfin {g : levi q → ℂ} (hg : g ∈ coefficientFunctionSpace B) :
      g ∈ weakExponentSpace k ⊔ positiveExponentSpace k := by
    apply mem_sup_of_isRightFinite
    refine isRightFinite_of_mem_coefficientFunctionSpace hB k.range ?_ hg
    rintro _ ⟨n, rfl⟩ y
    have hcent := Subgroup.mem_center_iff.mp (literalSplitComponentHom_mem_center q a ha cₜ)
    exact ((Commute.symm (hcent y)).zpow_left n.toAdd).eq
  have hproj (g : levi q → ℂ) (hg : g ∈ coefficientFunctionSpace B) :
      weakPart k g ∈ coefficientFunctionSpace Bᵤ := by
    unfold coefficientFunctionSpace at hg
    induction hg using Submodule.iSup_induction' with
    | mem ℓ g hg =>
      obtain ⟨v, rfl⟩ := hg
      change weakPart k (fun y => ℓ.val (B.representation y v)) ∈ coefficientFunctionSpace Bᵤ
      rw [weakPart_zpowersHom_eq_literalJacquet_of_tempered q a ha rq c hc π htemp hB t ht ℓ.val v,
        weakPart_coefficient_eq_unitaryWeightProjection j
          (literalSplitComponentHom_mem_center q a ha) B.representation hB ℓ.val v]
      let v₀ : U := unitaryWeightProjection j (literalSplitComponentHom_mem_center q a ha)
        B.representation hB v
      let ℓ₀ := contragredientMap (Langlands.ProductFactorization.subrepresentationInclusion U) ℓ
      have h := matrixCoefficient_mem_coefficientFunctionSpace Bᵤ ℓ₀ v₀
      change (fun y => ℓ.val (B.representation y (v₀ : B))) ∈ coefficientFunctionSpace Bᵤ
      exact h
    | zero =>
      rw [weakPart_eq_of_mem k (Submodule.zero_mem _) (by simp)]
      exact Submodule.zero_mem _
    | add g g' hg hg' ih ih' =>
      rw [weakPart_add_of_mem k (hfin hg) (hfin hg')]
      exact Submodule.add_mem _ ih ih'
  exact hproj _ hg

/-- The semistandard index supplied by the opposite presenting cocharacter. -/
abbrev CocharacterPresentation.oppositeIndex (rq : CocharacterPresentation hG q) :
    SemistandardSpectralIndex i :=
  SemistandardSpectralIndex.ofCocharacter hG (-rq.cocharacter)

/-- The negated cocharacter presents the opposite index. -/
def CocharacterPresentation.oppositePresentation (rq : CocharacterPresentation hG q) :
    CocharacterPresentation hG rq.oppositeIndex :=
  ⟨-rq.cocharacter, rfl⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- The point subgroup of the opposite Levi equals that of the original Levi. -/
theorem CocharacterPresentation.oppositeIndex_levi_eq (rq : CocharacterPresentation hG q) :
    levi rq.oppositeIndex = levi q := by
  apply congrArg SubgroupFunctor.rationalPointSubgroup
  change Dynamic.centralizer (CommGroupScheme.groupHom (-rq.cocharacter) ≫ i) = q.levi
  rw [WavePacketPairing.groupHom_neg_cocharacter_comp, Dynamic.centralizer_inverseCocharacter,
    rq.levi_eq]

set_option maxHeartbeats 3200000 in
/-- The opposite weak term on the literal Levi is a coefficient of the
unitary Jacquet module of the opposite parabolic. -/
theorem oppositeWeakConstantTerm_mem_coefficientFunctionSpace_unitaryJacquet
    (rq : CocharacterPresentation hG q)
    {Ab : CommGroupScheme (Spec (CommRingCat.of F))}
    {ab : Ab.toGrp ⟶ (chosenLeviModel rq.oppositeIndex).scheme} (hab : IsSplitComponent ab)
    (π : SmoothRep.{0, u, uV} ℂ (rationalPoints G)) (htemp : IsNormalizedExponentTempered hG π)
    (t : Fˣ) (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0))
    {f : rationalPoints G → ℂ} (hf : f ∈ coefficientFunctionSpace π) :
    (WavePacketPairing.oppositeWeakConstantTerm rq t f ∘
        MulEquiv.subgroupCongr rq.oppositeIndex_levi_eq) ∈
      coefficientFunctionSpace (literalUnitaryJacquetSmoothRep hab π) := by
  have hw := weakDynamicConstantTerm_mem_coefficientFunctionSpace_unitaryJacquet hab
    rq.oppositePresentation π htemp t ht hf
  suffices hh :
      (weakPart (zpowersHom _ (dynamicCocharPoint rq.oppositePresentation.hom t))
        (dynamicConstantTerm rq.oppositePresentation.hom t f) ∘
          MulEquiv.subgroupCongr rq.oppositePresentation.levi_eq_dynamicLeviPoints) =
        WavePacketPairing.oppositeWeakConstantTerm rq t f ∘
          MulEquiv.subgroupCongr rq.oppositeIndex_levi_eq by
    rwa [hh] at hw
  funext x
  let eval (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
      (hx : (x : rationalPoints G) ∈ dynamicLeviPoints χ) : ℂ :=
    weakPart (zpowersHom _ (dynamicCocharPoint χ t)) (dynamicConstantTerm χ t f) ⟨x, hx⟩
  have heval {χ χ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} (h : χ = χ')
      (hx : (x : rationalPoints G) ∈ dynamicLeviPoints χ)
      (hx' : (x : rationalPoints G) ∈ dynamicLeviPoints χ') : eval χ hx = eval χ' hx' := by
    cases h
    rfl
  exact heval (WavePacketPairing.groupHom_neg_cocharacter_comp rq) _ _

end Langlands.HarishChandraSchwartz.RationalSemistandard
