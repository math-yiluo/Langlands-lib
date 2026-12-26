import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversionsProof
import Langlands.Endoscopy.GenericIntertwining.PairAssembly
import Langlands.LocalFactor.Harmonic.DualityProof

/-! # The Arthur line of a classical Weyl arrow -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.CommonClosureWeilDeligne Langlands.LocalFactor.CommonClosureGammaAnalytic
open ClassicalTits ClassicalWeight ClassicalFold ClassicalPinned ArthurNormalization Aubert.General
open CoTempered.WeylInversions (move)
open RelativeInversions PadicLift
open scoped Classical Pointwise

universe u v l g t w

namespace PadicClassical

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {ψ : AdditiveCharacter F E} (C : Constants.{u,v} F E ψ)
  (ν : ∀ k : InversionField F E, SelfDualMeasure F k.val (traceCharacter F E k.val k.property ψ))

/-- Forget the measures and the quadratic character when recording the fields
contributing to the Langlands product. -/
def rootFields : RootData F E ψ → RankOneFields (InversionField F E)
  | .sl A => .sl ⟨A.L, A.le⟩
  | .su A B _ _ _ _ _ => .su ⟨A.L, A.le⟩ ⟨B.L, B.le⟩

private theorem measure_eq (μ μ' : SelfDualMeasure F E ψ) : μ = μ' := by
  let := (fieldData F E).topology
  obtain ⟨_, h⟩ := LocalFactors.padicFourierDuality p (E.asPadicField (p := p)) (fieldData F E)
  exact Subtype.ext ((h ψ.toAddChar ψ.continuous_toFun ψ.nontrivial).2.2.1 _ _ μ.property μ'.property)

theorem rootFields_factor (r : RootData F E ψ) :
    (rootFields r).factor (InversionField.constants F E C.e C.ε C.system ψ C.μ ν) =
      (r.toRank C.e C.ε C.system C.μ).factor := by
  cases r with
  | sl A =>
    simp only [rootFields, RankOneFields.factor, InversionField.constants, RootData.toRank,
      LiftScalar.RankOne.factor]
    rw [measure_eq (ν ⟨A.L, A.le⟩) A.measure]
  | su A B _ _ _ _ _ =>
    simp only [rootFields, RankOneFields.factor, InversionField.constants, RootData.toRank,
      LiftScalar.RankOne.factor]
    rw [measure_eq (ν ⟨A.L, A.le⟩) A.measure, measure_eq (ν ⟨B.L, B.le⟩) B.measure]

variable {k : Kind} {n : ℕ} (L M : Levi k n) (S : Splitting F E ψ)
  (pair : Weight n → Pair.{u,v} F E) (hc : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
  (a : Signed n) {ι : Type t} [Fintype ι] (wt : ι → Lattice n) (τ : ℂ → ι → ℂ)

/-- Reduced labels supply the fields, while the inverted dual weights supply
both local factors, with each shift computed in the block coordinates. -/
def weightLine : ArthurLine (InversionField F E) where
  roots := (inverted (labels L) (labels M) a.act).toList.map fun j =>
    rootFields (S.root C.μ (shape L j))
  L z s := ∏ β ∈ inverted (positiveWeights L) (positiveWeights M) (move a),
    Langlands.Endoscopy.LocalFactor.pairL F E (pair β) C.Φ (s + blockExponent wt β (τ z))
  epsilon z s := ∏ β ∈ inverted (positiveWeights L) (positiveWeights M) (move a),
    (conditionalEpsilonValue F C.e C.ε C.system E ψ C.μ.val (pair β) (hc β) C.Φ
      (s + blockExponent wt β (τ z)) : ℂ)

theorem weightLine_weyl :
    (weightLine C L M S pair hc a wt τ).weyl
      (InversionField.constants F E C.e C.ε C.system ψ C.μ ν) =
      ∏ j ∈ inverted (labels L) (labels M) a.act,
        ((S.root C.μ (shape L j)).toRank C.e C.ε C.system C.μ).factor := by
  rw [ArthurLine.weyl, weightLine, List.map_map, Finset.prod_map_toList]
  exact Finset.prod_congr rfl fun j _ => rootFields_factor C ν _

theorem weightLine_scalar (z : ℂ) :
    (weightLine C L M S pair hc a wt τ).scalar
      (InversionField.constants F E C.e C.ε C.system ψ C.μ ν) z =
      weylFactor C L M S pair hc a wt (τ z) := by
  rw [ArthurLine.scalar, weightLine_weyl, weylFactor]
  simp only [weightLine, Langlands.Endoscopy.LocalFactor.arthurGamma, add_zero, zero_add,
    Finset.prod_div_distrib, Finset.prod_mul_distrib]
  rw [div_eq_mul_inv, inv_div]

private theorem analytic_prod {B : Type*} (s : Finset B) (f : B → ℂ → ℂ) (z : ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) z) : AnalyticAt ℂ (fun x => ∏ i ∈ s, f i x) z := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact analyticAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

/-- Analyticity of the actual representative correction, including the
epsilon factors at the half twist. -/
theorem arrowAt_analytic (z : ℂ) (hτ : ∀ i, AnalyticAt ℂ (fun x => τ x i) z) :
    AnalyticAt ℂ (fun x => (arrowAt C L M S pair hc a wt (τ x) : ℂ)) z := by
  simp only [arrowAt, multiplier, Units.val_mul, Units.coe_prod]
  apply analyticAt_const.mul
  apply analytic_prod
  intro β
  have hb : AnalyticAt ℂ (fun x => blockExponent wt β (τ x)) z := by
    have e : (fun x => blockExponent wt β (τ x)) =
        ∑ i, (fun x => τ x i * ((β (wt i) : ℤ) : ℂ)) := by
      ext x
      rw [Finset.sum_apply]
      rfl
    rw [e]
    exact Finset.analyticAt_sum Finset.univ fun i _ => (hτ i).mul analyticAt_const
  exact (conditionalEpsilonValue_analyticAt F C.e C.ε C.system E ψ C.μ.val (pair β) (hc β) C.Φ _
    (commonClosureSpectralAnalytic F C.e C.ε C.system E ψ C.μ.val _ _)).comp
    (hb.add analyticAt_const)

variable {K : Type l} [Field K] {G : Type g} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] {η : Type w} {D D' : Parabolic G}

/-- The actual same-Levi factor with the representative correction evaluates
to the inverse Arthur scalar. This equality uses totalized division. -/
theorem weightLine_normalization (std : η → Parabolic G) (U : Frame k n K G)
    (x : Lift D D') (hi : D ∈ Set.range std) (hj : D' ∈ Set.range std)
    (hu : U.Faithful) (hm : M.Standard) (ha : L.Relative M a)
    (hx : U.read x.rep = matrix k K a)
    (hL : nilradicalWeights U L D.P = positiveWeights L)
    (hM : nilradicalWeights U M D'.P = positiveWeights M)
    (hp : WeightPartition std D.M U L) (z : ℂ) :
    (arrowAt C L M S pair hc a wt (τ z) : ℂ) *
      (normalizingFactor std D.M C.conventions (frameWeightData U L wt pair hc)
        (τ z) D.toLevi x.pullback)⁻¹ =
      ((weightLine C L M S pair hc a wt τ).scalar
        (InversionField.constants F E C.e C.ε C.system ψ C.μ ν) z)⁻¹ := by
  obtain ⟨i, rfl⟩ := hi
  obtain ⟨j, rfl⟩ := hj
  have h := (padicArthurInversions std U L M i j x a hu hm ha hx hL hM hp).2 C S pair hc wt
  rw [h.2 (τ z), weightLine_scalar, mul_inv, mul_inv_cancel_left₀ (Units.ne_zero _)]

end PadicClassical
end Langlands.Endoscopy.GenericIntertwining
