import Langlands.Covering.CentralCoverBoundaryOperators
import Langlands.Covering.CentralCoverConvolutionLevelAverage
import Langlands.Covering.CentralCoverHarishChandraBoxCompact
import Langlands.Covering.CentralCoverLocalFinitenessBoundaryReduction
import Langlands.Covering.CentralCoverRationalLiftEstimates
import Langlands.Covering.CentralCoverResidualOperators
import Langlands.Covering.CentralCoverSolutionComponents
import Langlands.Global.AdelicLocalFinitenessChamberWeights

/-! # The compact boundary model for the covering equations -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open scoped Classical CategoryTheory.MonObj ENNReal Manifold

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
open AdelicSiegelFactors HarishChandraDecomposition StandardConstantTerm StandardParabolicFamily
open WeightedSiegel RepresentationGrowth LeftCosetSpace

namespace CoverLocalFinitenessData

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] {π : E →* AdelicGroupPoints F G}
  {Δ : Type u} {r n : ℕ} {W : TopologicalSpace.Opens (Fin n → ℂ)}
  (X : CoverLocalFinitenessData E Δ r n W)

/-- In the negative central directions, the normalizing constant coefficient never vanishes. -/
theorem mdifferentiableOn_dirCoeff (hX : X.IsAdmissible π) (J : Δ → Prop) (ε : Fin r → Bool)
    (k : {β : Δ // ¬ J β} ⊕ Fin r) (q : Fin (X.dirDegree J k)) :
    MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) (fun s => X.dirCoeff J s ε k q) univ := by
  rcases k with β | j
  · exact hX.2.2.2.2.2.1 β.1 q (ContinuousLinearMap.id ℂ ℂ)
  · cases hε : ε j
    · have hnum : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ)
          (fun s => (X.centralD j s).coeff (X.centralDegree j - q)) univ :=
        hX.2.2.2.2.2.2.2 j _ (ContinuousLinearMap.id ℂ ℂ)
      have hden : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ)
          (fun s => (X.centralD j s).coeff 0) univ :=
        hX.2.2.2.2.2.2.2 j 0 (ContinuousLinearMap.id ℂ ℂ)
      exact (hnum.div hden fun s _ => (hX.2.2.2.2.2.2.1 j s).2.2).congr
        fun s _ => by simp [dirCoeff, hε]
    · have hcoeff : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ)
          (fun s => (X.centralD j s).coeff q) univ :=
        hX.2.2.2.2.2.2.2 j q (ContinuousLinearMap.id ℂ ℂ)
      exact hcoeff.congr fun s _ => by simp [dirCoeff, hε]

end CoverLocalFinitenessData

namespace CoverStandardRadicalLifts

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {𝓕 : StandardParabolicFamily F G}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (j : CoverStandardRadicalLifts 𝓕 π σ) (hπ : IsFiniteCentralCovering π)
  (hσ : IsRationalLift π σ)

local notation "A" => AdelicGroupPoints F G
local notation "Δ" => simpleRelativeRoots 𝓕.i 𝓕.ν
local notation "P₀" => Standard.parabolicScheme 𝓕.i 𝓕.ν ∅
local notation "p₀" => Standard.parabolicHom 𝓕.i 𝓕.ν ∅
local notation "t₀" => torusToStandardParabolic F G 𝓕.T 𝓕.i 𝓕.ν
local notation "H₀" => RealCharacterDual F P₀
local notation "V" => RealCharacterDual F 𝓕.T.toGrp
local notation "J[" P "]" => 𝓕.finsetIndex P
local notation "roots[" P "]" => (fun β : Δ => Subtype.val β ∈ Subtype.val J[P])
local notation "Λ" => MonoidHom.range (parabolicRationalLift σ p₀)
local notation "Parts" => {P : Finset (characterLattice 𝓕.T) // P ∈ 𝓕.simpleRootFinset.powerset}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

private local instance : IsClosedImmersion (p₀).hom.hom.left :=
  Standard.isClosedSubgroup_parabolicHom 𝓕.i 𝓕.ν ∅

private local instance : IsAffine (P₀).X.left := isAffine_of_isAffineHom (p₀).hom.hom.left

include hπ in
private theorem foldedComponent_sum {f : E → ℂ} (hf : Measurable f)
    (hΛ : IsLeftInvariantUnder Λ f) :
    ∑ P : Parts, j.foldedComponent hσ P.val f = f := by
  let c (P : Finset (characterLattice 𝓕.T)) := j.foldedComponent hσ P f
  change ∑ P : Parts, c P.val = f
  rw [Finset.sum_coe_sort 𝓕.simpleRootFinset.powerset]
  simp only [c, foldedComponent, sum_alternatingSum]
  rw [j.foldedConstantTerm_eq_constantTerm hπ hσ _ hf hΛ]
  rw [𝓕.finsetIndex_simpleRootFinset]
  let U := standardUnipotent 𝓕.i 𝓕.ν (Subtype.val 𝓕.top)
  let closed := isClosed_adelicPoints_standardUnipotent F G 𝓕.i 𝓕.ν (Subtype.val 𝓕.top)
  have hu : ∀ v : adelicPoints F G U, v = 1 := by
    change ∀ v : adelicPoints F G (standardUnipotent 𝓕.i 𝓕.ν (Subtype.val 𝓕.top)), v = 1
    rw [← 𝓕.finsetIndex_simpleRootFinset]
    exact fun v => Subtype.ext (𝓕.coe_eq_one_of_mem_top v)
  let : IsClosed (adelicPoints F G U : Set A) := closed
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G U) :=
    compactSpace_standardUnipotent F G 𝓕.i 𝓕.ν 𝓕.connectedReductive 𝓕.maximalSplit
      𝓕.generic 𝓕.top.val 𝓕.top.property
  let : IsProbabilityMeasure (normalizedRationalQuotientHaarMeasure F G U) :=
    normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G U
  funext x
  unfold constantTerm coverQuotientConstantTerm
  simp_rw [hu, map_one, one_mul]
  rw [integral_const]
  simp [Measure.real_def]

variable {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom 𝓕.i 𝓕.ν ∅) K)
  [Fintype (simpleRelativeRoots 𝓕.i 𝓕.ν)] [DecidableEq (simpleRelativeRoots 𝓕.i 𝓕.ν)]
  {r : ℕ}
  (e : RealCharacterDual F (Standard.parabolicScheme 𝓕.i 𝓕.ν ∅) ≃L[ℝ]
    ((simpleRelativeRoots 𝓕.i 𝓕.ν → ℝ) × (Fin r → ℝ)))

local notation "coords" => (chamberCoords hK e ∘ π)
local notation "Dir[" P "]" => ({β : Δ // ¬ roots[P] β} ⊕ Fin r)
local notation "frame[" ra "," rb "," τ "]" =>
  coverStandardWeightedHaar 𝓕.i 𝓕.ν hπ (siegelWeight (chamberCoords hK e) ra rb τ)
local notation "qE" => LeftCosetSpace.mk σ.range

private theorem measurePreserving_coverBoundaryQuotient (ra : Δ → ℝ) (rb : Fin r → ℝ)
    (τ : Δ → ℝ) :
    MeasurePreserving qE (frame[ra,rb,τ])
      (coverAutomorphicMeasure hK hπ σ (localFinitenessLogWeight ra rb ∘ e)
        (siegelHeightRegion e τ)) := by
  have hframe : frame[ra,rb,τ] = coverFrameMeasure hK hπ
      (localFinitenessLogWeight ra rb ∘ e) (siegelHeightRegion e τ) := by
    change frame[ra,rb,τ] = coverFrameMeasure hK hπ
      (localFinitenessLogWeight ra rb ∘ e) (e ⁻¹' siegelRegion τ)
    simp only [coverStandardWeightedHaar, coverFrameMeasure, chamberDensity_eq_siegelWeight]
  rw [hframe]
  exact measurePreserving_coverFrameToAutomorphic hK hπ _ _

variable {Ua : simpleRelativeRoots 𝓕.i 𝓕.ν → GroupScheme (Spec (CommRingCat.of F))}
  [∀ α, IsAffine (Ua α).X.left] {uMap : ∀ α, Ua α ⟶ G}
  [∀ α, IsClosedImmersion (uMap α).hom.hom.left]
  {t : simpleRelativeRoots 𝓕.i 𝓕.ν → AdelicGroupPoints F 𝓕.T.toGrp}
  {z : Fin r → AdelicGroupPoints F 𝓕.T.toGrp}
  (D : LocalFinitenessCoverData π σ 𝓕.i 𝓕.ν uMap t z)
  {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (rho : MatrixRepresentation G (Fin N)) (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  {n : ℕ} {W : TopologicalSpace.Opens (Fin n → ℂ)}
  (X : CoverLocalFinitenessData E (simpleRelativeRoots 𝓕.i 𝓕.ν) r n W) (L : Subgroup E)

local notation "Growth[" R "]" => UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L
local notation "value[" R "]" => UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
local notation "eval[" R "]" => UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π σ hN hrho R L

/-- A standard parabolic family with split Siegel coordinates and a controlled rational
reduction gives a compact boundary model near every parameter. -/
def CoverBoundaryModelConstructionStatement
    {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (rT : T₀ ⟶ 𝓕.T)
    (dT : V ≃L[ℝ] H₀) (step : Δ → ℝ) : Prop :=
  have := ‹Fintype Δ›
  Nonempty (CoverStandardRadicalLifts 𝓕 π σ) → IsRationalLift π σ →
    X.IsAdmissible π → IsFiniteLevelSubgroup π L → IsCompact (L : Set E) →
    IsSiegelAlgebraicSetup F G 𝓕.T 𝓕.i 𝓕.ν T₀ rT →
    (∀ h, dT h = realCharacterDualMap F 𝓕.T.toGrp P₀ t₀ h) →
    (∀ α, 0 < step α) →
    (∀ (h : V) (α : Δ), (e (dT h)).1 α = h α.val / step α) →
    (∀ h : V, (e (dT h)).2 = 0 → realCharacterDualMap F 𝓕.T.toGrp G 𝓕.i h = 0) →
    (∀ α, e (characterLog F P₀ (map F 𝓕.T.toGrp P₀ t₀ (t α))) = (Pi.single α 1, 0)) →
    (∀ l, e (characterLog F P₀ (map F 𝓕.T.toGrp P₀ t₀ (z l))) = (0, Pi.single l 1)) →
    ∀ [Module.Free ℤ (rationalCharacters P₀)] [Module.Finite ℤ (rationalCharacters P₀)]
    (θ : Δ → ℝ) (Ω : Set (FiniteAdelicGroupPoints F G)), IsCompact Ω →
    ∀ (M heightPower : ℝ), 0 < M → 0 ≤ heightPower →
    (∀ x : A, ∃ q : rationalSubgroup F G,
      finite F G (q.val * x) ∈ Ω ∧ (∀ α, θ α ≤ (e (hK.height (q.val * x))).1 α) ∧
      adelicHeight F G rho (q.val * x) ≤ M * adelicHeight F G rho x ^ heightPower) →
    ∀ (s₀ : W),
    ∃ (i₀ : X.Idx), X.c i₀ s₀ ≠ 0 ∧
      ∃ (B : Type v) (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℂ B) (_ : CompleteSpace B)
        (C : Type (max u v)) (_ : NormedAddCommGroup C) (_ : InnerProductSpace ℂ C) (_ : CompleteSpace C),
        Nonempty (X.BoundaryModel hπ D rho hN hrho hsmooth hcalc L i₀ s₀ B C)

set_option maxHeartbeats 1500000 in
theorem exists_boundaryModel
    {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (rT : T₀ ⟶ 𝓕.T)
    (dT : V ≃L[ℝ] H₀) (step : Δ → ℝ) :
    CoverBoundaryModelConstructionStatement hπ hK e D hsmooth rho hcalc hN hrho X L rT dT step := by
  rintro ⟨j⟩ hσ hX hL hLc hsetup hd hstep hRoot hCen het hez _ _ θ Ω hΩ M heightPower hM hpower
    hY s₀
  let a := D.a
  let zz := D.central
  have hca (β : Δ) (x : E) : coords (a β * x) = coords x + (Pi.single β 1, 0) := by
    have hproj : π (a β) = map F 𝓕.T.toGrp G 𝓕.i (t β) := D.project_torusLift _
    change e (hK.height (π (a β * x))) = e (hK.height (π x)) + _
    rw [map_mul, hproj, ← het β]
    exact AdelicSiegelFactors.isCoordinateShift_torus hK
      e.toLinearEquiv.toLinearMap (t β) (π x)
  have hcz (l : Fin r) (x : E) : coords (zz l * x) = coords x + (0, Pi.single l 1) := by
    have hproj : π (zz l) = map F 𝓕.T.toGrp G 𝓕.i (z l) := D.project_torusLift _
    change e (hK.height (π (zz l * x))) = e (hK.height (π x)) + _
    rw [map_mul, hproj, ← hez l]
    exact AdelicSiegelFactors.isCoordinateShift_torus hK
      e.toLinearEquiv.toLinearMap (z l) (π x)
  obtain ⟨haN, hzN⟩ := isLiftedLeviNormalizingPoint_of_groupData hπ D
  obtain ⟨i₀, hi₀⟩ := hX.2.2.2.1 s₀
  have hc : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) (X.c i₀) univ :=
    hX.2.2.1 i₀ (ContinuousLinearMap.id ℂ ℂ)
  let rootIn : Parts → Δ → Prop := fun P => roots[P.val]
  let m (P : Parts) (_ε : Fin r → Bool) : Dir[P.val] → ℕ := X.dirDegree (rootIn P)
  let p (s : W) (P : Parts) (ε : Fin r → Bool) (k : Dir[P.val]) : Fin (m P ε k) → ℂ :=
    X.dirCoeff (rootIn P) s ε k
  let Msum (s : W) : ℝ := ∑ P : Parts, ∑ ε : Fin r → Bool, ∑ k : Dir[P.val],
    ∑ q : Fin (m P ε k), ‖p s P ε k q‖
  have hMsum : Continuous Msum :=
    continuous_finsetSum _ fun P _ => continuous_finsetSum _ fun ε _ =>
      continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun q _ =>
        (continuousOn_univ.mp (X.mdifferentiableOn_dirCoeff hX (rootIn P) ε k q).continuousOn).norm
  let Mc := Msum s₀ + 1
  let S : Set W := {s | X.c i₀ s ≠ 0 ∧ Msum s < Mc}
  have hSo : IsOpen S :=
    (isOpen_ne_fun (continuousOn_univ.mp hc.continuousOn) continuous_const).inter
      (isOpen_lt hMsum continuous_const)
  have hs₀S : s₀ ∈ S := ⟨hi₀, lt_add_one _⟩
  have hpS (s : W) (hs : s ∈ S) (P : Parts) (ε : Fin r → Bool) (k : Dir[P.val]) :
      ∑ q, ‖p s P ε k q‖ ≤ Mc := by
    refine le_trans ?_ hs.2.le
    refine le_trans ?_ (Finset.single_le_sum (f := fun P : Parts => ∑ ε : Fin r → Bool,
      ∑ k : Dir[P.val], ∑ q : Fin (m P ε k), ‖p s P ε k q‖)
      (fun P _ => by positivity) (Finset.mem_univ P))
    refine le_trans ?_ (Finset.single_le_sum (f := fun ε : Fin r → Bool =>
      ∑ k : Dir[P.val], ∑ q : Fin (m P ε k), ‖p s P ε k q‖)
      (fun ε _ => by positivity) (Finset.mem_univ ε))
    exact Finset.single_le_sum (f := fun k : Dir[P.val] =>
      ∑ q : Fin (m P ε k), ‖p s P ε k q‖) (fun k _ => by positivity) (Finset.mem_univ k)
  have hp (P : Parts) (ε : Fin r → Bool) (k : Dir[P.val]) (q : Fin (m P ε k)) :
      MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) (fun s => p s P ε k q) S :=
    (X.mdifferentiableOn_dirCoeff hX (rootIn P) ε k q).mono (subset_univ S)
  have hb (k : Fin (X.m i₀)) :
      MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) (X.normalizedCoefficient i₀ k) S := by
    have hbk : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) (X.b i₀ k) univ :=
      hX.2.1 i₀ k (ContinuousLinearMap.id ℂ ℂ)
    exact (hbk.mono (subset_univ S)).div (hc.mono (subset_univ S)) (fun _ hs => hs.1)
  obtain ⟨h', hh', havg⟩ := coverConvolutionLevelAverage hπ L hL hLc (Fin (X.m i₀))
    (X.h i₀) (hX.1 i₀)
  obtain ⟨δ, -, hsm⟩ := WithRationalLift.coverSiegelHilbertSmoothing
    hK hπ hσ rho hsmooth hcalc hN hrho Δ r e θ Ω hΩ M heightPower hM hpower hY
      (Fin (X.m i₀)) h' (fun k => (hh' k).1)
  let τ (α : Δ) := θ α - δ - 1
  have hτ (α : Δ) : τ α + δ < θ α := by dsimp [τ]; linarith
  obtain ⟨Rres, -, hres⟩ := j.coverResidualOperators hπ hK e hσ a zz hca hcz
    (fun P β => haN β J[P.val]) (fun P l => hzN l J[P.val]) τ Mc
  obtain ⟨Remb, -, hemb⟩ := j.coverChamberEmbedding hπ hK e hσ a zz hca hcz
    Parts (fun P => J[P.val]) (fun P β => haN β J[P.val]) (fun P l => hzN l J[P.val]) τ Mc
  obtain ⟨cBox, hcBox, hBox⟩ := j.coverHarishChandraBoxCompact.{u,v,v} hK hπ rT hsmooth rho
    hcalc hN hrho dT e step hσ 𝓕.connectedReductive hsetup hd hstep hRoot hCen
  obtain ⟨cScalar, -, hScalar⟩ := j.coverHarishChandraBoxCompact.{u,v,0} hK hπ rT hsmooth rho
    hcalc hN hrho dT e step hσ 𝓕.connectedReductive hsetup hd hstep hRoot hCen
  let rate := max (max Rres Remb) (max cBox cScalar)
  have hrateRes : Rres ≤ rate := (le_max_left _ _).trans (le_max_left _ _)
  have hrateEmb : Remb ≤ rate := (le_max_right _ _).trans (le_max_left _ _)
  have hrateBox : cBox ≤ rate := (le_max_left _ _).trans (le_max_right _ _)
  have hrateScalar : cScalar ≤ rate := (le_max_right _ _).trans (le_max_right _ _)
  let ra : Δ → ℝ := fun _ => rate
  let rb : Fin r → ℝ := fun _ => rate
  let ell : H₀ → ℝ := localFinitenessLogWeight ra rb ∘ e
  have hell : Continuous ell := (continuous_localFinitenessLogWeight ra rb).comp e.continuous
  obtain ⟨-, hexp, -⟩ := adelicLocalFinitenessChamberWeight hK rho e ra rb
    (fun _ => (hcBox.trans_le hrateBox).le)
  obtain ⟨Cweight, weightPower, hCweight, hweightPower, hweight⟩ := hexp hN hrho
  obtain ⟨R₀, hR₀, hsmR⟩ := hsm τ hτ ell hell Cweight weightPower hCweight hweightPower hweight
  obtain ⟨Ksm, hKsm⟩ := hsmR R₀ le_rfl L (fun k => (hh' k).2)
  obtain ⟨Tcomp, Lsh, hTcomp, hLsh, -, hbd⟩ :=
    hres ra rb (fun _ => hrateRes) (fun _ => hrateRes)
  let μW := frame[ra,rb,τ]
  let μQ := coverAutomorphicMeasure hK hπ σ ell (siegelHeightRegion e τ)
  let B := CoverHilbertSpace hK hπ σ ell (siegelHeightRegion e τ)
  have hmp : MeasurePreserving qE μW μQ := measurePreserving_coverBoundaryQuotient hπ hK e ra rb τ
  let emb : B →ₗᵢ[ℂ] Lp ℂ 2 μW := Lp.compMeasurePreservingₗᵢ ℂ qE hmp
  let Fib : Fin (X.m i₀) → Type v := fun _ => B
  let := UniformGrowthFrechetSpace.isTopologicalAddGroup hsmooth hcalc rho π σ hN hrho R₀ L
    hπ.isCoveringMap
  let := UniformGrowthFrechetSpace.continuousSMul hsmooth hcalc rho π σ hN hrho R₀ L
    hπ.isCoveringMap
  let smoothSum : PiLp 2 Fib →L[ℂ] Growth[R₀] :=
    ∑ k, Ksm k ∘L PiLp.proj (p := 2) (𝕜 := ℂ) (β := Fib) k
  have hT (P : Parts) (ε : Fin r → Bool) := hBox ra rb (fun _ => hrateBox)
    (fun _ => hrateBox) τ P.val ε (m P ε) R₀ hR₀ L hL (PiLp 2 Fib) smoothSum
  choose Tbox _ hTc hTae using hT
  let coefficients : W → B →L[ℂ] PiLp 2 Fib := fun s =>
    piAssemble fun k => X.normalizedCoefficient i₀ k s • ContinuousLinearMap.id ℂ B
  have hcoeff : IsHolomorphicOperatorFamilyOn 𝓘(ℂ, Fin n → ℂ) coefficients S := by
    refine IsHolomorphicOperatorFamilyOn.piAssemble fun k => ?_
    intro y φ
    refine ((hb k).mul (mdifferentiableOn_const (c := φ y))).congr fun s _ => ?_
    simp only [_root_.smul_apply, map_smul, smul_eq_mul]
    rfl
  have hsmoothCoefficients (s : W) (y : B) :
      smoothSum (coefficients s y) = X.combinedSmoothing hπ rho hN hrho hsmooth hcalc L Ksm s y := by
    simp only [smoothSum, coefficients, CoverLocalFinitenessData.combinedSmoothing,
      _root_.sum_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    change Ksm k (X.normalizedCoefficient i₀ k s • y) = _
    rw [map_smul]
  let lhs := coverBoundaryLhs coords rootIn μW τ m Tcomp Lsh emb p
  let rhs := coverBoundaryRhs coords rootIn μW τ m Tbox coefficients
  have hcompat (y : B)
      (hy : X.combinedSmoothing hπ rho hN hrho hsmooth hcalc L Ksm s₀ y = 0) :
      rhs s₀ y = 0 := by
    refine PiLp.ext fun ω => ?_
    rcases ω with ⟨P, ε, _ | k⟩
    · rw [PiLp.zero_apply]
      change Tbox P ε (coefficients s₀ y) = 0
      have hzero : smoothSum (coefficients s₀ y) = smoothSum 0 := by
        rw [hsmoothCoefficients, hy, map_zero]
      have h1 := hTae P ε (coefficients s₀ y)
      rw [hzero] at h1
      have h2 : Tbox P ε (coefficients s₀ y) = Tbox P ε 0 :=
        Lp.ext (h1.trans (hTae P ε 0).symm)
      rw [h2, map_zero]
    · rw [PiLp.zero_apply]
      rfl
  have hlift : ∀ s ∈ S, ∀ R, R₀ ≤ R → ∀ f ∈ X.solutions hπ D rho hN hrho hsmooth hcalc R L s,
      ∃ y : B, lhs s y = rhs s y ∧
        ∀ x, eval[R₀] x (X.combinedSmoothing hπ rho hN hrho hsmooth hcalc L Ksm s y) =
          ∑ k, X.normalizedCoefficient i₀ k s * coverRightConvolution hπ (X.h i₀ k) (value[R] f) x := by
    intro s hs R hR f hf
    let φ := value[R] f
    have hφc : Continuous φ := f.property.2.1
    have hφm : Measurable φ := hφc.measurable
    have hφΛ : IsLeftInvariantUnder Λ φ := by
      rintro _ ⟨q, rfl⟩ x
      exact f.property.1 _ ⟨_, rfl⟩ x
    let component (P : Parts) := j.foldedComponent hσ P.val φ
    have hcm (P : Parts) : Measurable (component P) := by
      have hm := Finset.measurable_sum P.val.powerset
        (f := fun S => ((-1 : ℂ) ^ (P.val \ S).card) • j.foldedConstantTerm hσ S φ)
        fun S _ => (j.measurable_foldedConstantTerm hπ hσ S hφm).const_smul _
      convert hm using 1
      funext x
      simp [component, foldedComponent, alternatingSum, Finset.sum_apply]
    have hci (P : Parts) : ∀ h ∈ j.coverCosetSubgroup J[P.val], ∀ x, component P (h * x) = component P x := by
      obtain ⟨hΛ, hU⟩ := j.foldedComponent_invariant hπ hσ P.val φ fun Q => by
        rw [j.foldedConstantTerm_eq_constantTerm hπ hσ Q hφm hφΛ]
        exact j.constantTerm_invariant hπ hσ J[Q] hφm hφΛ
      exact invariant_sup _ _ _ hΛ hU
    have hsum : φ =ᵐ[μW] fun x => ∑ P, component P x := by
      refine Eventually.of_forall fun x => ?_
      have hx := congrFun (foldedComponent_sum j hπ hσ hφm hφΛ) x
      rw [Finset.sum_apply] at hx
      exact hx.symm
    have hbox (P : Parts) (ε : Fin r → Bool) :
        MemLp (component P) 2 (μW.restrict (orthantBox coords τ (rootIn P) ε (m P ε))) := by
      let := UniformGrowthFrechetSpace.continuousSMul hsmooth hcalc rho π σ hN hrho R L
        hπ.isCoveringMap
      obtain ⟨T₁, -, -, hT₁⟩ := hScalar ra rb (fun _ => hrateScalar) (fun _ => hrateScalar)
        τ P.val ε (m P ε) R (hR₀.trans hR) L hL ℂ ((ContinuousLinearMap.id ℂ ℂ).smulRight f)
      have h₁ := hT₁ 1
      have hone : (ContinuousLinearMap.id ℂ ℂ).smulRight f 1 = f := by simp
      rw [hone] at h₁
      exact (Lp.memLp (T₁ 1)).ae_eq h₁
    have hzero (P : Parts) (ε : Fin r → Bool) (k : Dir[P.val]) :
        coverResidualFun (orthantShift a zz (rootIn P) ε k) (p s P ε k) (component P) = 0 :=
      j.coverSolutionResidual D X hπ hσ hX s φ hφc hφΛ hf.2.1 hf.2.2 P.val ε k
    obtain ⟨C, -, hC⟩ := hemb ra rb (fun _ => hrateEmb) (fun _ => hrateEmb) m (p s) (hpS s hs)
    have hφmem : MemLp φ 2 μW := (hC φ component hφm hcm hci hsum hbox
      (fun P ε k => MemLp.zero.ae_eq (EventuallyEq.of_eq (hzero P ε k).symm))).1
    let fbar : LeftCosetSpace σ.range → ℂ := LeftCosetSpace.lift σ.range φ
      (fun q x => f.property.1 q.val q.property x)
    have hfbarm : Measurable fbar := measurable_from_quotient.mpr hφm
    have hfbar : fbar ∘ qE = φ := funext fun x => LeftCosetSpace.lift_mk _ _ _ x
    have hmem : MemLp fbar 2 μQ := by
      rw [← hmp.map_eq]
      exact (memLp_map_measure_iff hfbarm.aestronglyMeasurable hmp.measurable.aemeasurable).mpr
        (hfbar.symm ▸ hφmem)
    let y : B := hmem.toLp fbar
    have hyae : (y : LeftCosetSpace σ.range → ℂ) =ᵐ[μQ] fbar := hmem.coeFn_toLp
    have hey : (emb y : E → ℂ) =ᵐ[μW] φ := by
      rw [← hfbar]
      exact (Lp.coeFn_compMeasurePreserving y hmp).trans
        (hmp.quasiMeasurePreserving.ae_eq_comp hyae)
    let := hπ.locallyCompactSpace
    let := isHaarMeasure_coverHaarMeasure hπ
    have havgφ := havg φ hφc.locallyIntegrable f.property.2.2.1 (fun k => X.b i₀ k s)
      (X.c i₀ s) (hf.1 i₀)
    have hnorm (x : E) (g : Fin (X.m i₀) → ℂ)
        (hg : ∑ k, X.b i₀ k s * g k = X.c i₀ s * φ x) :
        ∑ k, X.normalizedCoefficient i₀ k s * g k = φ x := by
      have hdiv : ∑ k, X.normalizedCoefficient i₀ k s * g k =
          (∑ k, X.b i₀ k s * g k) / X.c i₀ s := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold CoverLocalFinitenessData.normalizedCoefficient
        ring
      rw [hdiv, hg, mul_div_cancel_left₀ _ hs.1]
    have hv (x : E) :
        eval[R₀] x (X.combinedSmoothing hπ rho hN hrho hsmooth hcalc L Ksm s y) = φ x := by
      simp only [CoverLocalFinitenessData.combinedSmoothing, _root_.sum_apply, map_sum,
        _root_.smul_apply, map_smul, smul_eq_mul]
      refine hnorm x _ ?_
      rw [← havgφ x]
      refine Finset.sum_congr rfl fun k _ => ?_
      change X.b i₀ k s * value[R₀] (Ksm k y) x = _
      rw [hKsm k y fbar hfbarm hyae.symm x, hfbar]
    have hvalue : value[R₀] (smoothSum (coefficients s y)) = φ := by
      rw [hsmoothCoefficients]
      exact funext hv
    refine ⟨y, PiLp.ext fun ω => ?_, fun x => (hv x).trans (hnorm x _ (hf.1 i₀ x)).symm⟩
    rcases ω with ⟨P, ε, _ | k⟩
    · let box := orthantBox coords τ (rootIn P) ε (m P ε)
      change LpToLpRestrictCLM E ℂ ℂ μW 2 box (Tcomp P (emb y)) = Tbox P ε (coefficients s y)
      apply Lp.ext
      have h1 := LpToLpRestrictCLM_coeFn ℂ box (Tcomp P (emb y))
      have h2 := ae_restrict_of_ae (s := box) (hTcomp P (emb y) φ hφm hey.symm)
      have h3 := hTae P ε (coefficients s y)
      rw [hvalue] at h3
      exact h1.trans (EventuallyEq.trans h2 h3.symm)
    · let pos := orthantPos coords τ (rootIn P) ε
      let residual := residualOperator (Lsh P ε k) (p s P ε k) (emb y)
      change LpToLpRestrictCLM E ℂ ℂ μW 2 pos residual =
        (0 : PiLp 2 Fib →L[ℂ] Lp ℂ 2 (μW.restrict pos)) (coefficients s y)
      rw [_root_.zero_apply]
      apply Lp.ext
      have hr := coverResidualOperator_ae (Lsh P ε k) (orthantShift a zz (rootIn P) ε k)
        (component P) (emb y) (fun q => hLsh P ε k q (emb y) φ hφm hey.symm) (p s P ε k)
      rw [hzero P ε k] at hr
      exact (LpToLpRestrictCLM_coeFn ℂ pos residual).trans
        (EventuallyEq.trans (ae_restrict_of_ae hr) (Lp.coeFn_zero ℂ 2 _).symm)
  obtain ⟨Cb, hCb, hbound⟩ := hbd m (p s₀) (hpS s₀ hs₀S)
  refine ⟨i₀, hi₀, B, inferInstance, inferInstance, inferInstance, _, inferInstance, inferInstance,
    inferInstance, ⟨{
      S := S
      isOpen_S := hSo
      mem_S := hs₀S
      R₀ := R₀
      lhs := lhs
      rhs := rhs
      holomorphic_lhs := ?_
      holomorphic_rhs := ?_
      embedding_lhs := ?_
      compact_rhs := ?_
      K := Ksm
      compatible := hcompat
      lift_solution := hlift }⟩⟩
  · exact isHolomorphicOperatorFamilyOn_coverBoundaryLhs coords rootIn μW τ m
      𝓘(ℂ, Fin n → ℂ) S Tcomp Lsh emb p hp
  · exact isHolomorphicOperatorFamilyOn_coverBoundaryRhs coords rootIn μW τ m
      𝓘(ℂ, Fin n → ℂ) S Tbox coefficients hcoeff
  · exact isEmbedding_coverBoundaryLhs coords rootIn μW τ m Tcomp Lsh emb p s₀ Cb hCb hbound
  · exact isCompactOperator_coverBoundaryRhs coords rootIn μW τ m Tbox hTc coefficients s₀

end CoverStandardRadicalLifts

end Langlands.Covering.CentralCover
