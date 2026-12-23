import Langlands.Covering.KazhdanPatterson.KPJointArchVanish

/-! # Signed cancellation in the presence of weights at other infinite places -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open scoped Classical Matrix.Norms.Operator NNReal
namespace Langlands.KazhdanPatterson.KPArchRadial
open BaseChange JacquetLanglands TraceFormula QuotientIntegration KTheory NumberField Global Function
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open private integral_compact_average from Langlands.Covering.KazhdanPatterson.KPJointArchVanish
open private integral_eq_of_update from Langlands.Covering.KazhdanPatterson.KPArchJointFubini
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K]
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun v : I => GeneralLinear 2 (KTheory.placeCompletion K (.inr v))
local notation "G" => (∀ v : I, (L) v)
local notation "B" => fun x v => baseChange K (KTheory.placeCompletion K (.inr v)) 2 x
local notation "Q" => fun x v => LeftQuotient (glCentralizer ((B) x v))

/-- Cancellation on the orbit at one place for every fixed complementary tuple. -/
def VanishesOnArchSlice (x : GeneralLinear 2 K) (v : I) (a : G → ℂ) : Prop :=
  ∀ (y : G) (ν : Measure ((Q) x v)), ν.Regular →
    (∀ g, MeasurePreserving (rightTranslate _ g) ν ν) →
    (∫ q, a (update y v (linearOrbit x v q)) ∂ν) = 0

theorem VanishesOnArchSlice.integral_other {x : GeneralLinear 2 K} {v : I} {a : G → ℂ}
    (hz : VanishesOnArchSlice x v a) (η : ∀ w : I, Measure ((Q) x w)) (hrη : ∀ w, (η w).Regular)
    (hi : ∀ g, MeasurePreserving (rightTranslate _ g) (η v) (η v))
    {w : I} (hw : w ≠ v) (l : (Q) x w → ℂ) :
    (∫ q, l (q w) * a (fun j => linearOrbit x j (q j)) ∂Measure.pi η) = 0 := by
  have hs : ∀ j : I, SigmaCompactSpace ((Q) x j) := fun j => (orbitQuotient_topology x j).2.2
  have hm : ∀ j, (η j).Regular := hrη
  have hn : ∀ j : I, Nonempty ((Q) x j) := fun j => ⟨leftQuotientMap _ 1⟩
  let f := fun q : ∀ j, (Q) x j => l (q w) * a (fun j => linearOrbit x j (q j))
  by_cases hf : Integrable f (Measure.pi η)
  · refine (integral_eq_of_update η v hf (integrable_zero _ _ _) ?_).trans (integral_zero _ _)
    intro q
    let y := fun j => linearOrbit x j (q j)
    have he (z : (Q) x v) : (fun j => linearOrbit x j (update q v z j)) =
        update y v (linearOrbit x v z) := by
      funext j
      by_cases hj : j = v
      · subst j; simp only [update_self]
      · simp only [update_of_ne hj, y]
    simp only [f, he, update_of_ne hw, integral_const_mul, hz y (η v) (hrη v) hi, mul_zero,
      Pi.zero_apply, integral_zero]
  · exact integral_undef hf

variable [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ) [IsLocallyFiniteMeasure α]
    {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
    {C : KPTraceCoverData hζ 2 c} {he : Even n} {T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he}

theorem VanishesOnArchSlice.splitSource {x : GeneralLinear 2 K} (hr : IsRegularSemisimple x)
    {v : I} {a : G → ℂ} (ha : IsJointSphericalTest a) (hT : ∀ w, MatchesSplitScalar (T w))
    (hz : ∀ t, VanishesOnArchSlice x v (splitTranslate a t)) :
    VanishesOnArchSlice x v (kpJointSplitSource α a) := by
  intro y ν hrν hi
  obtain ⟨ht,hc,hs⟩ := orbitQuotient_topology x v
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  have hL : ∀ w : I, T2Space ((L) w) := fun w => by
    have : T2Space (KTheory.placeCompletion K (.inr w)) := inferInstanceAs (T2Space w.Completion)
    infer_instance
  let p := fun q => update y v (linearOrbit x v q)
  have hp : IsProperMap p := (isClosedEmbedding_update y v).isProperMap.comp
    (proper_linearOrbit x v (n := 1) (by rwa [pow_one])).1
  let z := update y v ((B) x v)
  obtain ⟨S,hS,hX,_⟩ := compact_restriction α ha.2.1 hT z 1
  have hS' (q : (Q) x v) : kpJointSplitSource α a (p q) =
      kpJointSplitSource (α.restrict S) a (p q) := by
    let g := update (1 : G) v (Quotient.out q)
    have heq : p q = g⁻¹ * z * g := by
      funext w
      by_cases hw : w = v
      · subst w
        simp only [p, z, g, Pi.mul_apply, Pi.inv_apply, update_self]
        exact (congrArg (linearOrbit x v) (Quotient.out_eq q)).symm
      · simp only [p, z, g, Pi.mul_apply, Pi.inv_apply, update_of_ne hw, Pi.one_apply,
          inv_one, one_mul, mul_one]
    rw [heq,hX]
  refine (integral_congr_ae (ae_of_all _ hS')).trans ?_
  exact integral_compact_average (μ := ν) α hp continuous_splitTuple ha.1 ha.2.1
    (fun t => hz t y ν hrν hi) hS

variable {𝕜 : Type} [RCLike 𝕜] (p : ArchimedeanPlaceModel K 𝕜)
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
    (θ : Measure (InfiniteAdelicGL K 2)) [θ.IsHaarMeasure]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
    (s : KPSplitPair K)

theorem signed_vanishes_slice
    (h : let t := s.tests K (factors p)
         placeMass p θ (unitaryLaw p) t.1 + s.coeff * placeMass p θ (unitaryLaw p) t.2 = 0)
    {x : GeneralLinear 2 K} (hr : IsRegularSemisimple x)
    (hx : HasEqualModulusSplit (modelIso p ((B) x p.place))) (hT : ∀ v, MatchesSplitScalar (T v)) :
    VanishesOnArchSlice x p.place (kpJointSplitSource α (signedJointSource p θ s)) := by
  refine VanishesOnArchSlice.splitSource α hr (signedJointSource_spherical p θ s) hT ?_
  intro t y ν hrν hi
  let : MeasurableSpace 𝕜 := borel _
  have : BorelSpace 𝕜 := ⟨rfl⟩
  exact signed_equalModulus_orbit p Measure.addHaar θ s h t y x hx ν hi

end Langlands.KazhdanPatterson.KPArchRadial
