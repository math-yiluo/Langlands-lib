import Langlands.Covering.KazhdanPatterson.KPRankTwoJointOrbitEvaluation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global
open scoped Classical
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r : ℕ} (S : Finset (FinitePlace K))
local notation "V" => KTheory.NumberFieldPlace K
local notation "I" => NumberField.InfinitePlace K
local notation "G" => AdelicGL K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "C" => twistedCentralizer (MonoidHom.id _)
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "B" => fun w => baseChange K (KTheory.placeCompletion K w) r
local notation "E" => kpAdelicGLEval r
local notation "X" => RationalGL K r

set_option quotPrecheck false
local notation "Q" => fun x : X => LeftQuotient (C (R x))
local notation "J" => fun x : X => ∀ v : I, OrbitCoordinate x (.inr v)
local notation "P" => fun x : X => ∀ v : FinitePlace K, OrbitCoordinate x (.inl v) → ℂ

/-- Agreement of the global weight with a weight on a single local orbit. -/
def OrbitWeightAt (hr : r ≠ 0) (x : X) (v : V) (W : (Q) x → ℝ) (l : OrbitCoordinate x v → ℝ) : Prop :=
  ∀ g : G, W (Quotient.mk _ ((kpTraceNormSplit hr).symm g).2) = l (Quotient.mk _ (E v g))

/-- The measure conditions used in the unweighted comparisons. -/
def InvariantOrbitMeasure (x : X) (v : V) (ν : Measure (OrbitCoordinate x v)) : Prop :=
  ν.Regular ∧ ∀ g : (L) v, MeasurePreserving (rightTranslate (C ((B) v x)) g) ν ν

/-- The two global factorizations and the ordinary unweighted matching at each block. -/
structure JointOrbitComparison (hr : r ≠ 0) (x y : X) (a d : (J) x → ℂ) (f u : (P) x)
    (F U : (Q) x → ℂ) : Prop where
  regular : IsRegularSemisimple x
  regular' : IsRegularSemisimple y
  support : kpTraceWeylSupport x regular ⊆ S
  support' : kpTraceWeylSupport y regular' ⊆ S
  linear : JointOrbitFactors S hr x a f F
  cover : JointOrbitFactors S hr x d u U
  infinite_eq : ∀ ν : ∀ v : I, Measure (OrbitCoordinate x (.inr v)),
    (∀ v, InvariantOrbitMeasure x (.inr v) (ν v)) →
    infiniteOrbitFactor x ν a = infiniteOrbitFactor y ν d
  finite_eq : ∀ v ∈ S, ∀ ρ : Measure (OrbitCoordinate x (.inl v)),
    InvariantOrbitMeasure x (.inl v) ρ → finiteOrbitFactor x v ρ (f v) = finiteOrbitFactor y v ρ (u v)

variable {S}
  {hr : r ≠ 0}
  {x y : RationalGL K r}
  {a d : (∀ v : NumberField.InfinitePlace K, OrbitCoordinate x (.inr v)) → ℂ}
  {f u : ∀ v : FinitePlace K, OrbitCoordinate x (.inl v) → ℂ}
  {F U : LeftQuotient (twistedCentralizer (MonoidHom.id _) (kpTraceNormOneEmbedding K r x)) → ℂ}
  {η : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) (kpTraceNormOneEmbedding K r x)))}
  {ν : ∀ v : NumberField.InfinitePlace K, Measure (OrbitCoordinate x (.inr v))}
  {ρ : ∀ v : S, Measure (OrbitCoordinate x (.inl v.val))} {c : ℂ}
  {W : LeftQuotient (twistedCentralizer (MonoidHom.id _) (kpTraceNormOneEmbedding K r x)) → ℝ}

theorem JointOrbitEvaluation.mul_infinite (he : JointOrbitEvaluation S hr x η ν ρ c)
    (hy : IsRegularSemisimple y) (hs : kpTraceWeylSupport y hy ⊆ S)
    (hF : JointOrbitFactors S hr x a f F) (v : I) {l : OrbitCoordinate x (.inr v) → ℝ}
    (hw : OrbitWeightAt hr x (.inr v) W l) :
    (∫ q, (W q : ℂ) * F q ∂η) = infiniteOrbitFactor y ν (fun q => (l (q v) : ℂ) * a q) *
      (∏ w : S, finiteOrbitFactor y w.val (ρ w) (f w.val)) * c := by
  refine he y hy hs _ f (fun q => (W q : ℂ) * F q) ?_
  intro g
  dsimp only
  rw [hw g, hF g, ← mul_assoc, ← mul_assoc]

private theorem prod_update_mul {ι : Type} [DecidableEq ι] {A : ι → Type}
    (s : Finset ι) (f : ∀ i, A i → ℂ) (q : ∀ i, A i) (v : ι) (hv : v ∈ s) (l : A v → ℝ) :
    (∏ w ∈ s, Function.update f v (fun t => (l t : ℂ) * f v t) w (q w)) =
      (l (q v) : ℂ) * ∏ w ∈ s, f w (q w) := by
  rw [← Finset.mul_prod_erase s _ hv, ← Finset.mul_prod_erase s (fun w => f w (q w)) hv,
    Function.update_self, ← mul_assoc]
  congr 1
  exact Finset.prod_congr rfl fun w hw => by rw [Function.update_of_ne (Finset.mem_erase.mp hw).1]

theorem JointOrbitEvaluation.mul_finite (he : JointOrbitEvaluation S hr x η ν ρ c)
    (hy : IsRegularSemisimple y) (hs : kpTraceWeylSupport y hy ⊆ S)
    (hF : JointOrbitFactors S hr x a f F) (v : S) {l : OrbitCoordinate x (.inl v.val) → ℝ}
    (hw : OrbitWeightAt hr x (.inl v.val) W l) :
    (∫ q, (W q : ℂ) * F q ∂η) = infiniteOrbitFactor y ν a *
      (finiteOrbitFactor y v.val (ρ v) (fun t => (l t : ℂ) * f v.val t) *
        ∏ w ∈ Finset.univ.erase v, finiteOrbitFactor y w.val (ρ w) (f w.val)) * c := by
  let f' : (P) x := Function.update f v.val (fun t => (l t : ℂ) * f v.val t)
  have h' : JointOrbitFactors S hr x a f' (fun q => (W q : ℂ) * F q) := by
    intro g
    dsimp only [f']
    rw [hF g, hw g, prod_update_mul S f (fun w => Quotient.mk _ (E (.inl w) g)) v.val v.property l,
      ← mul_assoc, mul_left_comm]
  rw [he y hy hs a f' _ h', ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  have heq : f' v.val = fun t => (l t : ℂ) * f v.val t := Function.update_self ..
  rw [heq]
  refine congrArg (· * c) (congrArg (_ * ·) (congrArg (_ * ·) (Finset.prod_congr rfl ?_)))
  intro w hw
  have hne : w.val ≠ v.val := fun h => (Finset.mem_erase.mp hw).1 (Subtype.ext h)
  rw [show f' w.val = f w.val from Function.update_of_ne hne _ _]

/-- At an infinite place only the jointly integrated archimedean factor changes. -/
theorem JointOrbitComparison.infinite_difference (h : JointOrbitComparison S hr x y a d f u F U)
    (he : JointOrbitEvaluation S hr x η ν ρ c)
    (hρ : ∀ w : S, InvariantOrbitMeasure x (.inl w.val) (ρ w))
    (v : I) {l : OrbitCoordinate x (.inr v) → ℝ} (hw : OrbitWeightAt hr x (.inr v) W l) :
    (∫ q, (W q : ℂ) * F q ∂η) - (∫ q, (W q : ℂ) * U q ∂η) =
      (infiniteOrbitFactor x ν (fun q => (l (q v) : ℂ) * a q) -
        infiniteOrbitFactor y ν (fun q => (l (q v) : ℂ) * d q)) *
      (∏ w : S, finiteOrbitFactor x w.val (ρ w) (f w.val)) * c := by
  have hp := Finset.prod_congr (s₁ := Finset.univ) rfl fun w : S => fun _ =>
    h.finite_eq w.val w.property (ρ w) (hρ w)
  rw [he.mul_infinite h.regular h.support h.linear v hw,
    he.mul_infinite h.regular' h.support' h.cover v hw, ← hp, sub_mul, sub_mul]

/-- At a finite place only its own orbital factor changes. -/
theorem JointOrbitComparison.finite_difference (h : JointOrbitComparison S hr x y a d f u F U)
    (he : JointOrbitEvaluation S hr x η ν ρ c)
    (hν : ∀ w : I, InvariantOrbitMeasure x (.inr w) (ν w))
    (hρ : ∀ w : S, InvariantOrbitMeasure x (.inl w.val) (ρ w))
    (v : S) {l : OrbitCoordinate x (.inl v.val) → ℝ} (hw : OrbitWeightAt hr x (.inl v.val) W l) :
    (∫ q, (W q : ℂ) * F q ∂η) - (∫ q, (W q : ℂ) * U q ∂η) =
      infiniteOrbitFactor x ν a *
      ((finiteOrbitFactor x v.val (ρ v) (fun q => (l q : ℂ) * f v.val q) -
        finiteOrbitFactor y v.val (ρ v) (fun q => (l q : ℂ) * u v.val q)) *
        ∏ w ∈ Finset.univ.erase v, finiteOrbitFactor x w.val (ρ w) (f w.val)) * c := by
  have hp := Finset.prod_congr (s₁ := Finset.univ.erase v) rfl fun w : S => fun _ =>
    h.finite_eq w.val w.property (ρ w) (hρ w)
  rw [he.mul_finite h.regular h.support h.linear v hw,
    he.mul_finite h.regular' h.support' h.cover v hw, ← hp, ← h.infinite_eq ν hν,
    sub_mul, mul_sub, sub_mul]

end Langlands.KazhdanPatterson.RankTwoMoments
