import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalDynamicWeakContinuedExpansion

/-! # The weak coefficient expansion from a forward continuation -/

noncomputable section

set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV uP uI

open CategoryTheory AlgebraicGeometry Filter MeasureTheory Topology
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.DynamicUnipotentContainment

namespace Langlands.Plancherel.RationalDynamicSource

open Aubert.General Induction Jacquet
open Langlands.HarishChandraSchwartz (compactOpenCofinal_of_nonarchimedean unitaryWeightPart)
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open ActualCommonLeviTensor

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace3
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace3
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace4
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace4
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace5
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace5
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace6
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace6
  ActualCommonLeviV3.ambientMeasurable ActualCommonLeviV3.ambientBorel
  ActualCommonLeviV3.parabolicLocallyCompact ActualCommonLeviV3.leviLocallyCompact
  ActualCommonLeviV3.radicalLocallyCompact

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hG : IsConnectedReductive G)
  (t : Fˣ) (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0))
  (π : SmoothRep.{0, u, uP} ℂ (rationalPoints G)) (hπ : π.IsAdmissible)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : ∀ g : rationalPoints G, ∃ p : parabolic χ, ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (hOppK : ∀ g : rationalPoints G, ∃ p : oppositeParabolic χ, ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})

set_option hygiene false in
local notation "d" => decomposition χ
set_option hygiene false in
local notation "d'" => oppositeDecomposition χ
set_option hygiene false in
local notation "I" => normalizedInductionFunctor d (radical_isClosed χ)
set_option hygiene false in
local notation "D" => dynamicCasselmanPairingData χ t ht
set_option hygiene false in
local notation "R" => normalizedActionOfModulus π.representation (D).Nbar (D).M (D).hMNbar
  (dynamicParabolicModulus χ)
set_option hygiene false in
local notation "j" => dynamicContractingHom χ t
set_option hygiene false in
local notation "hj" => dynamicContractingHom_mem_center χ t
set_option hygiene false in
local notation "gamma" => (gammaReal χ K hK : ℂ)

variable {Branch : Type uI} [Fintype Branch]
  (A : Branch → SmoothRep.{0, u, uV} ℂ (levi χ))
  (z : Branch → unramifiedCharacters (normCharacters χ))
  (p : ∀ s, ForwardContinuation χ hRefl hCST hG K hK hPK hOppK (A s).contragredient)
  (U : Branch → Set (unramifiedCharacters (normCharacters χ)))
  (hUOpen : ∀ s, IsOpen (U s)) (hUNonempty : ∀ s, (U s).Nonempty)
  (hUContained : ∀ s, U s ⊆ forwardFullDomainRegion χ K hK (A s).contragredient)
  (hF : ∀ s, (z s)⁻¹ ∈ (p s).regularRegion)
  (E : ∀ s, π.representation.Equiv ((I).obj (twistObject χ (z s) (A s))).representation)

set_option hygiene false in
local notation "B" s:max => twistObject χ (z s) (A s)
set_option hygiene false in
local notation "ev" s:max => compactPictureEvalOne d K (A s)
set_option hygiene false in
local notation "evD" s:max => compactPictureEvalOne d' K (A s).contragredient
set_option hygiene false in
local notation "J" s:max => (p s).continuedOperator ⟨(z s)⁻¹, hF s⟩

include hπ hUOpen hUNonempty hUContained in
set_option maxHeartbeats 6200000 in
/-- At a regular parameter the actual weak coefficient is a sum of the
continued branch evaluations. The ambient equivalences attach the ordinary
and dual compact tests to the specified branches. -/
theorem dynamicWeakCoefficientTensor_eq_sum_of_forwardContinuations
    (hB : ∀ s, (B s).IsAdmissible) (hirr : ∀ s, (B s).IsIrreducible)
    (hne : ∀ s s', s ≠ s' → IsEmpty ((B s).representation.Equiv (B s').representation))
    (ψ : Branch → Multiplicative ℤ →* ℂˣ) (hψ : ∀ s n, ‖(ψ s n : ℂ)‖ = 1)
    (hscalar : ∀ s n x, (B s).representation (j n) x = (ψ s n : ℂ) • x)
    (hlen : Module.length (MonoidAlgebra ℂ (levi χ))
      (unitaryWeightPart j hj R).toRepresentation.asModule ≤ Fintype.card Branch)
    (w : CoefficientTensor π) (m : levi χ) :
    dynamicWeakCoefficientTensor χ t ht π hπ w m =
      ∑ s, gamma⁻¹ * ((parameterTransport χ (z s)).val m : ℂ) *
        coefficientTensorMap (A s) (TensorProduct.map (ev s) ((evD s).comp (J s))
          (compactCellCoefficientPicture χ hG K hK hPK (A s) (z s) (hB s) π (E s) w)) m := by
  classical
  have hnonzero (s : Branch) : ∃ l : (B s).contragredient, l ≠ 0 := by
    have hcof := compactOpenCofinal_of_nonarchimedean (levi χ)
    have hi : (B s).contragredient.IsIrreducible :=
      (SmoothRep.isIrreducible_contragredient_iff hcof _ (hB s)).mpr (hirr s)
    let : IsSimpleModule (MonoidAlgebra ℂ (levi χ)) (B s).contragredient.representation.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule _).mp hi
    let : Nontrivial (B s).contragredient :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ (levi χ)) (B s).contragredient.representation.asModule
    exact exists_ne 0
  choose l hl using hnonzero
  have hmap (s : Branch) := exists_dynamicWeakJacquetBranch χ hRefl hCST hG K hK hPK hOppK (A s)
    (p s) (hUOpen s) (hUNonempty s) (hUContained s) (z s) (hF s)
    π t ht (E s) (hB s) (l s) (hl s) (ψ s) (hψ s) (hscalar s)
  choose α β h using hmap
  have hγ : gamma ≠ 0 := Complex.ofReal_ne_zero.mpr (gammaReal_pos_of_smooth K hK χ).ne'
  have htest (s : Branch) := (h s).2.2.2.2
  have hsum := dynamicWeakCoefficientTensor_eq_sum_of_JacquetMaps χ t ht π hπ (fun s => B s)
    α β gamma hB hirr hne ψ hψ hscalar (fun s => (h s).1) (fun s => (h s).2.1) hγ hlen
    (fun s => by
      obtain ⟨l, hl, htest'⟩ := htest s
      exact ⟨l, hl, fun v m => htest' v m⟩) w m
  refine hsum.trans (Finset.sum_congr rfl fun s _ => ?_)
  let w' := dynamicJacquetBranchTensor χ t ht π (fun s => B s) α β s w
  have he := compactCellCoefficientPicture_eval χ hG K hK hPK (A s) (z s)
    hRefl hCST hOppK (p s) (hUOpen s) (hUNonempty s)
    (hUContained s) (hF s) (hB s) π (E s)
    ((α s).toLinearMap.comp (mk π.representation (D).Nbar))
    ((β s).toLinearMap.comp (mk (smoothContragredient π.representation) (D).N))
    (h s).2.2.1 (h s).2.2.2.1 w
  change gamma⁻¹ * coefficientTensorMap (B s) w' m = _
  rw [coefficientTensorMap_untwistWeakBranchTensor χ (A s) (z s) w' m, mul_assoc]
  exact congrArg (fun c : CoefficientTensor (A s) => gamma⁻¹ *
    (((parameterTransport χ (z s)).val m : ℂ) * coefficientTensorMap (A s) c m)) he.symm

end Langlands.Plancherel.RationalDynamicSource
