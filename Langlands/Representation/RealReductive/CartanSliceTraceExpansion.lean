import Langlands.Representation.Archimedean.HarishChandraRegularGermEquations
import Langlands.Representation.RealReductive.CartanSliceRadialDistribution
import Langlands.Representation.RealReductive.DiscreteSeriesHilbertCoefficientsProof
import Langlands.Representation.RealReductive.HarishChandraTraceCentralCharacter

/-! # The Weyl orbit expansion of trace characters on regular real Cartans -/

set_option autoImplicit false

noncomputable section

open Langlands.Algebra.HarishChandra Langlands.Analysis Langlands.Analysis.OperatorIdeals
  Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup MeasureTheory
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "𝔤ₘ" => ComplexGroupLieAlgebra I G
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤ₘ
local notation "Z" => Subalgebra.center ℂ U
local notation "Test" => ManifoldTestFunction I G
local notation "Reg" => Set.ofPred (IsHarishChandraRegular (G := G) I)

/-- The trace character has a common smooth representative on the regular locus.
Its local germs carry the prescribed infinitesimal character in the chart. -/
theorem exists_regularTraceRepresentative_with_centralGerms
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hR : R.IsInnerType) (π : HilbertRepresentation G) (hirr : π.IsIrreducible)
    (hunit : π.IsUnitary) (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (χ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (hχ : HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet) χ)
    (μ : Measure G) [μ.IsHaarMeasure]
    (hTrace : ∀ f : Test,
      IsTraceClass (integratedManifoldTestAction I π.action π.continuous_action μ f)) :
    ∃ (T : Test →ₗ[ℂ] ℂ) (Θ : G → ℂ),
      (∀ f, T f = operatorTrace (integratedManifoldTestAction I π.action π.continuous_action μ f)) ∧
      IsSmoothHaarRepresentativeOn I μ T Reg Θ ∧
      HasRegularEigenfunctionGerms Θ (R.expChartCentralCharacter χ) := by
  let πₘ : IrreducibleUnitaryHilbertRepresentation G R.maximalCompact :=
    { Space := π.Space
      action := π.action
      continuous_action := π.continuous_action
      unitary := hunit
      irreducible := hirr
      admissible := hadm }
  have hop (f : Test) : πₘ.integratedAction I μ f =
      integratedManifoldTestAction I π.action π.continuous_action μ f := by
    ext v
    rw [IrreducibleUnitaryHilbertRepresentation.integratedAction_apply,
      integratedManifoldTestAction_apply]
  have ht (f : Test) : IsTraceClass (πₘ.integratedAction I μ f) := hop f ▸ hTrace f
  let T := πₘ.characterTraceLinear I μ ht
  have hT (f : Test) :
      T f = operatorTrace (integratedManifoldTestAction I π.action π.continuous_action μ f) :=
    congrArg operatorTrace (hop f)
  have hG := R.isHarishChandraClass hR
  have hinv := (πₘ.isHarishChandraInvariantEigendistribution_characterTraceLinear I μ hG ht).1
  have hcentral := R.hasDistributionCentralCharacter_of_trace π hR hirr hunit hadm χ hχ μ T
    (fun f => ⟨hTrace f, hT f⟩)
  obtain ⟨Θ, hΘ, hGerm⟩ := hinv.exists_regularEigenfunctionGerms μ hG
    (R.isMulRightInvariant_of_isHaarMeasure μ) hcentral
  exact ⟨T, Θ, hT, hΘ, hGerm⟩

variable (𝔱 : LieSubalgebra ℝ R.lieAlgebra)

local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "e" => LieEquiv.toLinearEquiv (R.cartanSliceEquiv 𝔱)

variable {X : R.cartanSliceSubalgebra 𝔱} (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X)

/-- The normalization by the Cartan denominator expands over the complex Weyl
orbit in translated exponential coordinates, with initial adjoint eigenvalues at `b`. -/
def HasCartanSliceExpansion (ρ ν : H →ₗ[ℂ] ℂ) (b : G) (V : Set 𝔱) (Θ : G → ℂ) : Prop :=
  ∃ (a : Fin B.n → ℂ) (c : rootReflectionGroup H → ℂ),
    (∀ i, complexGroupAdjoint I b (B.b i) = a i • B.b i) ∧
    Set.EqOn (fun x => cartanChamberDenominator B ρ e a x * Θ (b * R.cartanSlice 𝔱 x))
      (fun x => ∑ᶠ w, c w * Complex.exp (cartanSliceWeylRate e ν w x)) V

set_option maxHeartbeats 600000 in
/-- The local eigenfunction equations with a regular central parameter
give the exponential expansion on any regular Cartan chamber. -/
theorem hasCartanSliceExpansion_of_regularEigenfunctionGerms
    [T2Space G] (hR : R.IsInnerType)
    (h𝔱 : R.IsCartanSubalgebra 𝔱) (hX : IsRealRegular H X) (C : WeightBasis H)
    (b : G) (hb : ∀ y : 𝔱, R.adjoint b y = y)
    {V : Set 𝔱} (hV : IsOpen V) (hconn : IsPreconnected V)
    (hreg : ∀ x ∈ V, R.IsRegular (b * R.cartanSlice 𝔱 x))
    (Θ : G → ℂ) (ν : H →ₗ[ℂ] ℂ) (hν : Function.Injective fun w : rootReflectionGroup H => w.val ν)
    (hΘ : HasRegularEigenfunctionGerms Θ
      (highestWeightVermaCentralCharacter (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱)
        hX (ν - C.rho X))) :
    R.HasCartanSliceExpansion 𝔱 B (C.rho X) ν b V Θ := by
  let hC := R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱
  let : Finite (rootReflectionGroup H) := hC.finite_rootReflectionGroup
  let : Fintype (rootReflectionGroup H) := Fintype.ofFinite _
  let ξ := SymmetricAlgebra.lift ((e).dualMap ν)
  obtain ⟨a, hbase, ha, hH, hweights⟩ := R.exists_cartanSliceTwist_of_regular 𝔱 B h𝔱 b
    (R.complexGroupAdjoint_fix_cartanSliceSubalgebra_of_adjoint_eq 𝔱 b hb) hreg
  have hLocal (x : 𝔱) (hx : x ∈ V) : ∃ f : Test,
      (f : G → ℂ) =ᶠ[nhds (b * R.cartanSlice 𝔱 x)] Θ ∧
      IsConjugationInvariantNear (f : G → ℂ) (b * R.cartanSlice 𝔱 x) ∧
      ∀ z : Z, rightEnvelopingEvaluation (b * R.cartanSlice 𝔱 x) f z.val =
        ξ (cartanRadialSymbol B (C.rho X) e z) * f.val (b * R.cartanSlice 𝔱 x) := by
    obtain ⟨f, hf, hinv, hcentral⟩ := hΘ _ (R.isHarishChandraRegular_of_isRegular hR (hreg x hx))
    refine ⟨f, hf, hinv, fun z => ?_⟩
    have hξ : ξ (cartanRadialSymbol B (C.rho X) e z) =
        highestWeightVermaCentralCharacter hC hX (ν - C.rho X) z :=
      eval_cartanRadialSymbol B hC hX (C.rho X) ν e z
    rw [hξ]
    exact hcentral z
  obtain ⟨c, hc⟩ := exists_sum_exp_of_cartanRadialEquations
    (E := R.lieAlgebra) (F := 𝔱) (G := G) B hC hX (C.rho X)
    (R.cartanSlice 𝔱) (R.contMDiff_cartanSlice 𝔱) (R.cartanSlice_zero 𝔱)
    (R.cartanSlice_add 𝔱 h𝔱) e (R.baseChange_sliceTangent_cartanSlice 𝔱) b a hV hconn
    ha (fun x _ => hH x) (fun x _ => hweights x) (cartanSliceWeylAction e) ξ
    (cartanSliceWeylRate e ν) (cartanSliceWeylRate_injective e ν hν)
    (eval_cartanSliceWeylAction_generator e ν)
    (exists_cartanRadialSymbol_of_weylInvariant hC hX B C e) Θ hLocal
  exact ⟨a, c, hbase, fun x hx => by simpa only [finsum_eq_sum_of_fintype] using hc hx⟩

end Langlands.RealReductive.RealReductiveGroup
