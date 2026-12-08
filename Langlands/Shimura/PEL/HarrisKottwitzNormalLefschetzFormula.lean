import Langlands.Shimura.PEL.HarrisKottwitzNormalLefschetzTrace
import Langlands.Shimura.PEL.HarrisKottwitzUniformizerLefschetzTrace
import Langlands.Shimura.PEL.HarrisKottwitzLefschetzCoefficients
import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzCohomologyDegreeBoundProof

/-! # The Lefschetz formula for a normal Harris refinement -/

noncomputable section

universe wS wR wBU wBV wBR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField IsDedekindDomain IsLocalRing _root_.Algebra Langlands.AbelianScheme
open HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Shimura.DecompositionGroupAction Langlands.GaloisRepresentation
open Langlands.Cohomology Langlands.Cohomology.EtaleSmoothProperInertia
open EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback EtaleGeometricDiagram
open EtaleTorsorTrace EtaleFrobeniusCorrespondenceLefschetz EtaleCorrespondenceCoefficientRefinement
open Langlands.Shimura.PEL.HarrisKottwitz
open Langlands.Shimura.SmallLevelGaloisTower

set_option autoImplicit false
set_option hygiene false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

open Langlands.Cohomology.PowerReductionRefinement

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)
  (v : Global.FinitePlace F) [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (ℓ : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "levelOver" U:max => (representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen).obj U
local notation "Xbar" U:max => (cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q).obj U
local notation "Rcoeff" => HarrisCoefficientIntegers K ℓ
local notation "m" => harrisCoefficientPrime ℓ
local notation "hm" => harrisCoefficientPrime_ne_zero ℓ
local notation "systemAt" U:max => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ m hm existence geometry
  (hRigid U)
local notation "schemes" => cmSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
  [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal] [Fintype (SmallCMResidualGroup D U V)]
  (e : ℕ) (he : CMHarrisLatticeScaled D ρ ℓ (smallCMInclusion D hVU) e)
  (MU : CMHarrisCoefficientModel v (levelOver U) (systemAt U))
  (MV : CMHarrisCoefficientModel v (levelOver V) (systemAt V))
  (Ψ : MV.model.left ⟶ MU.model.left) [Etale Ψ] [IsFinite Ψ]
  (hΨ : Ψ ≫ MU.model.hom = MV.model.hom)
  (hΨg : MV.genericInclusion ≫ Ψ =
    (schemes).map (smallCMInclusion D hVU) ≫ MU.genericInclusion)
  (φ : SmallCMResidualGroup D U V → (MV.model.left ⟶ MV.model.left))
  (hφ : ∀ γ, φ γ ≫ Ψ = Ψ)
  (hjφ : ∀ g : U.obj.subgroup, MV.genericInclusion ≫ φ (QuotientGroup.mk g) =
    (schemes).map (smallCMNormalInverseArrow D U V hVU g) ≫ MV.genericInclusion)
  {s t : ℕ} (f : (⟨V, s⟩ : CMScaledLevel D ρ ℓ) ⟶ ⟨U, t⟩)
  (Φ : MV.model.left ⟶ MU.model.left)
  (hΦ : Φ ≫ MU.model.hom = MV.model.hom)
  (hΦg : MV.genericInclusion ≫ Φ = (schemes).map f.hom ≫ MU.genericInclusion)

attribute [local instance] CMHarrisCoefficientModel.smooth CMHarrisCoefficientModel.proper

local notation "modelTorsor" => cmHarrisModelNormalTorsor D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry
  hRigid U V MU MV Ψ hΨ hVU hΨg φ hφ hjφ
local notation "normalScale" => m ^ e
local notation "transporterScale" => m ^ (t - s)

variable (lam : FinitePlacesAbove K ℓ)

attribute [local instance] harrisCoefficientComponentAlgebra

local notation "Λ" => FiniteCompletion K lam.1
local notation "Oλ" => CoefficientIntegers lam.1
local notation "xbar" => placeGeometricSpecialFibre v MU.model.hom
local notation "ybar" => placeGeometricSpecialFibre v MV.model.hom
local notation "pr" => placeGeometricSpecialToClosedFibre v MU.model.hom
local notation "prC" => placeGeometricSpecialToClosedFibre v MV.model.hom
local notation "sbar" => placeGeometricSpecialToResidueClosure v MU.model.hom
local notation "c₁" => placeClosedFibreMap v MU.model.hom MV.model.hom Ψ hΨ
local notation "c₂" => placeClosedFibreMap v MU.model.hom MV.model.hom Φ hΦ
local notation "c₁g" => placeGeometricSpecialFibreMap v MU.model.hom MV.model.hom Ψ hΨ
local notation "c₂g" => placeGeometricSpecialFibreMap v MU.model.hom MV.model.hom Φ hΦ
local notation "hg₁" => placeGeometricSpecialFibreMap_closed v MU.model.hom MV.model.hom Ψ hΨ
local notation "hg₂" => placeGeometricSpecialFibreMap_closed v MU.model.hom MV.model.hom Φ hΦ
local notation "fibreProjection" => pullback.fst MU.model.hom
  (Spec.map (CommRingCat.ofHom (residue (HeightOneSpectrum.valuationSubringAtPrime F v))))
local notation "closedDiagram" => MU.coefficients ⋙ inverseImage fibreProjection Rcoeff
local notation "specialTorsor" => placeSpecialAction v MU.model.hom modelTorsor MV.model.hom hΨ
local notation "relFrob" j:max => placeGeometricSpecialFrobenius v MU.model.hom j
local notation "coefficient" => cmHarrisNormalLefschetzCoefficient D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry
  hRigid U V hVU e he MU MV Ψ hΨ hΨg φ hφ hjφ f Φ hΦ hΦg

/-- The sum of the local coefficient traces over the fixed points of the normal refinement. -/
def cmHarrisNormalLefschetzFixedPointSum (π : Oλ) (j : ℕ) : Λ :=
  fixedPointSum Λ sbar (c₁' := c₁g) (c₂' := c₂g) (Fj := relFrob j)
    (cmHarrisUniformizerLefschetzCoefficient v MU.model.hom lam (π := π) closedDiagram j)
    (correspondenceCoefficient hg₁ hg₂
      (cmHarrisUniformizerCorrespondenceCoefficient lam π c₁ c₂ coefficient))

variable [∀ U : SmallCMLevel D, HasDerivedCategory.{wS} (ModuleSheaf (Xbar U) Rcoeff)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} Rcoeff)]

attribute [local instance] HasDerivedCategory.standard

section Degree

variable (i j : ℕ)

local notation "Hlev" => cmHarrisLambdaLevelCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i
local notation "genericCoh" U:max => cmHarrisLambdaCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ existence geometry
  (hRigid U) lam i
local notation "genericFrob" => ((genericCoh U).ρ ((localRestriction v
  (chosenClosureEmbedding (FinitePlace.embedding (K := F) v)) (geometricFrobeniusLift v)) ^ j)).asHom.hom
local notation "genericPull" => ((Hlev).map f.hom.op).hom.hom
local notation "genericTrace" => cmHarrisLambdaNormalTrace D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i U V hVU e he

/-- The trace of geometric Frobenius followed by the normalized pullback and normal trace. -/
def cmHarrisNormalLefschetzGenericTrace : Λ :=
  LinearMap.trace Λ _ ((genericTrace).comp ((genericPull).comp genericFrob))

private theorem normalLefschetzGenericTrace_eq_zero (hdiv : ∀ x : A, x ≠ 0 → IsUnit x)
    (hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) (hi : 2 * (n - 1) < i) :
    cmHarrisNormalLefschetzGenericTrace D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
      U V hVU e he f lam i j = 0 := by
  have hU := cmHarrisKottwitzCohomologyDegreeBound D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q ρ existence geometry hRigid U hdiv hn ℓ lam i hi
  let _ : Subsingleton (genericCoh U).V := hU
  have hzero : (genericTrace).comp ((genericPull).comp genericFrob) = 0 := Subsingleton.elim _ _
  unfold cmHarrisNormalLefschetzGenericTrace
  rw [hzero, map_zero]

end Degree

local notation "fixedTrace" π:max j:max => cmHarrisNormalLefschetzFixedPointSum D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry
  hRigid U V hVU e he MU MV Ψ hΨ hΨg φ hφ hjφ f Φ hΦ hΦg lam π j
local notation "genericAt" i:max j:max => cmHarrisNormalLefschetzGenericTrace D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry
  hRigid U V hVU e he f lam i j
local notation "specialTorsorFinite" => cmHarrisSpecialNormalTorsor_isFiniteGeometricTorsor D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence
  geometry hRigid U V MU MV Ψ hΨ hVU hΨg φ hφ hjφ

private theorem sum_range_eq_of_vanish {R : Type} [AddCommMonoid R]
    (u : ℕ → R) {N M : ℕ} (hN : ∀ i, N ≤ i → u i = 0) (hM : ∀ i, M ≤ i → u i = 0) :
    ∑ i ∈ Finset.range N, u i = ∑ i ∈ Finset.range M, u i := by
  have hsum (C : ℕ) (hC : C ≤ max N M) (hz : ∀ i, C ≤ i → u i = 0) :
      ∑ i ∈ Finset.range C, u i = ∑ i ∈ Finset.range (max N M), u i := by
    apply Finset.sum_subset (Finset.range_mono hC)
    intro i _ hi
    exact hz i (Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h)))
  exact (hsum N (le_max_left _ _) hN).trans (hsum M (le_max_right _ _) hM).symm

variable [HasDerivedCategory.{wBU} (ModuleSheaf xbar Oλ)]
  [HasDerivedCategory.{wBV} (ModuleSheaf ybar Oλ)] [HasDerivedCategory.{wBR} (ModuleCat Oλ)]

/-- For the normal refinement the fixed-point sum equals the alternating sum of generic
traces in the Harris cohomological range, with both coefficient scaling factors. -/
theorem cmHarrisNormalLefschetzFormula [Etale Φ] [IsProper Φ]
    (B : FrobeniusCorrespondenceLefschetzStatement.{0, wBU, wBV, wBR})
    (hdiv : ∀ x : A, x ≠ 0 → IsUnit x) (hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    {p₀ : ℕ} [Fact p₀.Prime] [v.asIdeal.LiesOver (rationalPrimePlace p₀).asIdeal]
    (hℓ : ℓ ≠ rationalPrimePlace p₀) {π : Oλ} (hπ : Irreducible π)
    {r : ℕ} (hr : 0 < r) (hassoc : Associated (m : Oλ) (π ^ r)) (j : ℕ) (hj : 0 < j) :
    Finite (fixedPoints sbar c₁g c₂g (relFrob j)) ∧
      (normalScale * transporterScale) •
        (∑ i : Fin (2 * (n - 1) + 1), (-1 : Λ) ^ i.val * genericAt i.val j) =
        fixedTrace π j := by
  have hbase := cmHarrisCoefficientSystem_powerCokernelSystem D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ ℓ m hm existence geometry (hRigid U)
  have hgeo := IsPowerCokernelSystem.map (b := (m : Rcoeff)) (inverseImage pr Rcoeff)
    (fun _ X => by rw [Functor.map_smul, (inverseImage pr Rcoeff).map_id X])
    (MU.powerCokernelSystem_inverseImage hbase fibreProjection)
  have hlisse := cmHarrisModelUniformizerReduction_isLisseReductionSystem D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U ρ ℓ m hm existence geometry
    (hRigid U) MU lam fibreProjection hπ hr hassoc
  let : Smooth (placeClosedFibreStructure v MU.model.hom) := placeClosedFibre_smooth v _
  let : IsProper (placeClosedFibreStructure v MU.model.hom) := placeClosedFibre_proper v _
  let : IsFinite c₁ := placeClosedFibreMap_finite v _ _ Ψ hΨ
  let : Etale c₁ := placeClosedFibreMap_etale v _ _ Ψ hΨ
  let : IsProper c₂ := placeClosedFibreMap_proper v _ _ Φ hΦ
  let : Etale c₂g := MorphismProperty.of_isPullback (P := @Etale)
    (placeGeometricSpecialFibreMap_closed_isPullback v _ _ Φ hΦ)
    (placeClosedFibreMap_etale v _ _ Φ hΦ)
  have hc : c₁ ≫ placeClosedFibreStructure v MU.model.hom =
      c₂ ≫ placeClosedFibreStructure v MU.model.hom :=
    (placeClosedFibreMap_structure v _ _ Ψ hΨ).trans (placeClosedFibreMap_structure v _ _ Φ hΦ).symm
  have hs : c₂g ≫ sbar = c₁g ≫ sbar :=
    (placeGeometricSpecialFibreMap_snd v _ _ Φ hΦ).trans
      (placeGeometricSpecialFibreMap_snd v _ _ Ψ hΨ).symm
  obtain ⟨hfinite, N, hN, hsum⟩ := cmHarrisUniformizerLefschetzFormula v MU.model.hom lam
    specialTorsor specialTorsorFinite hg₁ hg₂ closedDiagram coefficient B hℓ hc
    (placeGeometricSpecialFibreMap_closed_isPullback v _ _ Ψ hΨ) hs hr hassoc hgeo hlisse j hj
  refine ⟨hfinite, ?_⟩
  let raw i := lambdaTrace Λ (globalOperator specialTorsor specialTorsorFinite i
    (cmHarrisResidueFrobeniusCoefficient v MU.model.hom closedDiagram j)
    (correspondenceCoefficient hg₁ hg₂ coefficient))
  have htrace i : raw i = (normalScale * transporterScale) • genericAt i j :=
    cmHarrisNormalLefschetz_trace D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU e he MU MV Ψ hΨ hΨg
      φ hφ hjφ f Φ hΦ hΦg i j lam
  have hdeg i (hi : 2 * (n - 1) + 1 ≤ i) : raw i = 0 := by
    rw [htrace, normalLefschetzGenericTrace_eq_zero D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
      U V hVU e he f lam i j hdiv hn hi, nsmul_zero]
  calc
    _ = ∑ i : Fin (2 * (n - 1) + 1), (-1 : Λ) ^ i.val * raw i.val := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [htrace]
      simp only [nsmul_eq_mul]
      ac_rfl
    _ = ∑ i ∈ Finset.range N, (-1 : Λ) ^ i * raw i := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (-1 : Λ) ^ i * raw i)]
      exact sum_range_eq_of_vanish _ (fun i hi => by rw [hdeg i hi, mul_zero])
        (fun i hi => mul_eq_zero.mpr (Or.inr (hN i hi)))
    _ = _ := hsum

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
