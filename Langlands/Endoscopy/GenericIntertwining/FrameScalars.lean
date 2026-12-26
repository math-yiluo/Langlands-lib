import Langlands.Endoscopy.GenericIntertwining.AmbientFrame

/-! # Analytic and reflection properties of classical frame normalizers -/

noncomputable section
open Filter Topology
open scoped ComplexConjugate Classical
namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.CommonClosureWeilDeligne Langlands.LocalFactor.CommonClosureGammaAnalytic
open Langlands.Endoscopy.LocalFactor
open ClassicalTits ClassicalWeight ClassicalFold ClassicalPinned ArthurNormalization Aubert.General
open InversionProduct SignedPermutation ClassicalTable

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

namespace ArthurNormalization

variable (C : Conventions.{u,v} F E)

/-- The local factor is meromorphic for every continuous pair. -/
theorem rankOneFactor_meromorphic (A : Pair.{u,v} F E)
    (hA : A.toFiniteRepresentation.IsContinuous) (s : ℂ) :
    MeromorphicAt (rankOneFactor C A hA) s := by
  have hl (a : ℂ) : MeromorphicAt (fun z => pairL F E A C.Φ (a + z)) s :=
    shifted_meromorphic _ _ (card_gt_one F E) a s
  have he (t : ℂ) := conditionalEpsilonValue_analyticAt F C.e C.ε C.hε E C.ψ C.μ.val A hA C.Φ t
    (commonClosureSpectralAnalytic F C.e C.ε C.hε E C.ψ C.μ.val _ _)
  have h₀ := hl 0
  simp only [zero_add] at h₀
  have ht : AnalyticAt ℂ (fun z : ℂ => z + 1 / 2) s := analyticAt_id.add analyticAt_const
  have he' := (he (s + 1 / 2)).comp (f := fun z : ℂ => z + 1 / 2) (x := s) ht
  exact (h₀.mul he'.meromorphicAt).div ((he s).meromorphicAt.mul (hl 1))

/-- Spectral modulus comparisons used at opposite imaginary exponents.
The epsilon comparison only involves the quotient at distance one half. -/
structure ReflectedPair (A B : Pair.{u,v} F E)
    (hA : A.toFiniteRepresentation.IsContinuous) (hB : B.toFiniteRepresentation.IsContinuous) :
    Prop where
  euler : ∀ s : ℂ, ‖pairL F E B C.Φ (conj s)‖ = ‖pairL F E A C.Φ s‖
  epsilon : ∀ s : ℂ,
    ‖(conditionalEpsilonValue F C.e C.ε C.hε E C.ψ C.μ.val B hB C.Φ (conj s + 1 / 2) : ℂ) /
      (conditionalEpsilonValue F C.e C.ε C.hε E C.ψ C.μ.val B hB C.Φ (conj s) : ℂ)‖ =
    ‖(conditionalEpsilonValue F C.e C.ε C.hε E C.ψ C.μ.val A hA C.Φ (s + 1 / 2) : ℂ) /
      (conditionalEpsilonValue F C.e C.ε C.hε E C.ψ C.μ.val A hA C.Φ s : ℂ)‖

variable {C} {A B : Pair.{u,v} F E}
    {hA : A.toFiniteRepresentation.IsContinuous} {hB : B.toFiniteRepresentation.IsContinuous}

theorem ReflectedPair.norm_rankOneFactor (h : ReflectedPair C A B hA hB) (s : ℂ) :
    ‖rankOneFactor C B hB (conj s)‖ = ‖rankOneFactor C A hA s‖ := by
  have hl := h.euler (1 + s)
  rw [map_add, map_one] at hl
  have he := h.epsilon s
  rw [norm_div, norm_div] at he
  unfold rankOneFactor
  simp only [norm_div, norm_mul, h.euler s, hl]
  simp only [div_eq_mul_inv, mul_inv] at he ⊢
  linear_combination (‖pairL F E A C.Φ s‖ * ‖pairL F E A C.Φ (1 + s)‖⁻¹) * he

end ArthurNormalization

namespace PairAssembly.WeylWeights

variable {G : Type*} [Group G] [TopologicalSpace G] {D P : Parabolic G} {m : ℕ}
    {w : Lift D P} {x : PairAssembly.{u,v} F E m} {d : Direction m} {l : List (Root m)}
    {k : Type*} [Field k] {ι : Type*} [Fintype ι] {η : Type*}
    (W : x.WeylWeights w d l k ι η)

theorem meromorphic_normalizer (Q : LeviParabolic D.M) (hQ : Q ∈ parabolicsWithLevi W.std D.M)
    (R : LeviParabolic D.M) (hR : R ∈ parabolicsWithLevi W.std D.M) (s : ℂ) :
    MeromorphicAt (fun z => W.normalizer z Q R) s := by
  simp only [normalizer, normalizingFactor_frameWeightData W.partition _ _ _ _ _ hQ hR]
  refine MeromorphicAt.fun_prod fun β _ => ?_
  have he : AnalyticAt ℂ (fun z => blockExponent W.wt β (W.twist z)) s :=
    Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_const.mul analyticAt_id).mul analyticAt_const
  exact (rankOneFactor_meromorphic W.constants.conventions (W.pair β) (W.cont β) _).comp_analyticAt he

theorem reflected_exponent (hd : ∀ i, conj (W.direction i) = W.direction i)
    (β : Weight W.n) (t : ℝ) :
    blockExponent W.wt (-β) (W.twist (t * Complex.I)) =
      conj (blockExponent W.wt β (W.twist (t * Complex.I))) := by
  simp only [blockExponent, twist, Pi.neg_apply, Int.cast_neg, map_sum, map_mul, hd,
    Complex.conj_ofReal, Complex.conj_I, map_intCast, neg_mul, mul_neg]

/-- Negation identifies the two separating weight sets. -/
def OppositeWeights (W : x.WeylWeights w d l k ι η) (Q R : LeviParabolic D.M) : Prop :=
  ∀ β, β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P ↔
    -β ∈ nilradicalWeights W.frame W.L R.P \ nilradicalWeights W.frame W.L Q.P

theorem norm_normalizer (Q : LeviParabolic D.M) (hQ : Q ∈ parabolicsWithLevi W.std D.M)
    (R : LeviParabolic D.M) (hR : R ∈ parabolicsWithLevi W.std D.M)
    (hd : ∀ i, conj (W.direction i) = W.direction i) (hop : W.OppositeWeights Q R)
    (hp : ∀ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
      ReflectedPair W.constants.conventions (W.pair β) (W.pair (-β)) (W.cont β) (W.cont (-β)))
    (t : ℝ) :
    ‖W.normalizer (t * Complex.I) R Q‖ = ‖W.normalizer (t * Complex.I) Q R‖ := by
  unfold normalizer
  rw [normalizingFactor_frameWeightData W.partition _ _ _ _ _ hR hQ,
    normalizingFactor_frameWeightData W.partition _ _ _ _ _ hQ hR, norm_prod, norm_prod]
  symm
  refine Finset.prod_equiv (Equiv.neg _) hop ?_
  intro β hβ
  simp only [Equiv.neg_apply, W.reflected_exponent hd β, (hp β hβ).norm_rankOneFactor]

end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
