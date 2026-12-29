import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticSums

/-! # Quadratic orbital expansions and the unlifted formulas -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups Topology
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
set_option autoImplicit false
attribute [local instance] quadraticNumberField
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I J H : Type*}
  (r : I ↪ RealPlace K) {d : K} [Fact (¬ IsSquare d)]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  (θ : ∀ i, Torus (radicands r d i) →ₜ* ℂˣ)
  (hs : ∀ i, θ i (torusMinusOne _) = -1)

variable [Fintype I] [DecidableEq I] [Fintype J] [Fintype H]
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) (p : J → (I → Bool) → LocalRow d W →₀ ℂ)
  (c : H → LocalRow d W →₀ ℂ)
  (a t : I → ℝˣ) {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (radicands r d i) (u i))
  (ξ : HeckeCharacter (Extension d))
  (X : globalSamples r S d W → (Extension d)ˣ) (x : H → (Extension d)ˣ) (s : I → ℝˣ)

variable (hX : ∀ v, atReal r (hilbertMap d (X v)) = v.val)
  (b : Row d W →₀ ℂ)

/-- One finite regular part and a singular part represented by signed Jordan orbits. -/
def quadraticExpansion (y : QuadraticTest r θ S) : ℂ :=
  Finsupp.linearCombination ℂ (quadraticRows r θ a t ν ξ X s y) b +
    quadraticValues r θ hz A p c ξ x y

theorem quadraticExpansion_iff :
    Interpolates (quadraticRows r θ a t ν ξ X s)
      (quadraticExpansion r θ hz A p c a t ν ξ X x s b) ↔
    FiniteOrbitInterpolation r θ hz A p c a t ν ξ X x s := by
  change _ ↔ Interpolates (quadraticRows r θ a t ν ξ X s) (quadraticValues r θ hz A p c ξ x)
  constructor
  · intro h F
    obtain ⟨l, hl⟩ := h F
    refine ⟨l - b, fun y hy => ?_⟩
    rw [map_sub, hl y hy, quadraticExpansion, add_sub_cancel_left]
  · intro h F
    obtain ⟨l, hl⟩ := h F
    refine ⟨b + l, fun y hy => ?_⟩
    rw [map_add, hl y hy, quadraticExpansion]

/-- The torus expression at the projected points. -/
def torusExpansion (π : H → J) (y : Tests (radicands r d) × SchwartzBruhat (Coordinates S)) : ℂ :=
  Finsupp.linearCombination ℂ (fun v => sample (finiteTest d W) y.2 v *
    ev y.1 (realPart r v)) b +
  distribution (z ∘ π) (fun k => finiteDistribution (c k) y.2) y.1

/-- Transport an ordinary torus tuple to the auxiliary side. -/
def auxiliaryTuple (g : Tests (radicands r d)) :=
  compare (polarFamily_smooth r d θ) (transport (genuine _) g)

variable [Nonempty I] [NumberField.IsTotallyReal K]
  {T : Finset (FinitePlace K)} {V : Set (Coordinates T)}
  (w : FinitePoints d T) (hV : V ∈ 𝓝 (localCoords w)) (hr : Function.Surjective r)
  (hξ : FiniteNormalization r V θ ξ)

omit [DecidableEq I] in
include hr hV hξ in
theorem correction_cancel (l : (Extension d)ˣ) :
    finiteCorrection ξ l * character (polarFamily r d θ) (principalPairs r l) = 1 := by
  rw [finiteCorrection, (quadraticSampleComparison_finite_iff r d θ ξ w hV hr).mp hξ]
  exact polarProduct_cancel r d θ l

omit [DecidableEq I] in
include hs hr hV hξ in
theorem quadraticRows_compare :
    quadraticRows r θ a t ν ξ X s ∘ principalTestEquiv r (polarFamily_smooth r d θ) S =
      genuineRows r (sample (finiteTest d W)) a t ν (principalPairs r ∘ X) :=
  corrected_rows_eq r (polarFamily_smooth r d θ) (finiteCorrection ξ)
    (correction_cancel r θ ξ w hV hr hξ) a t ν (polarFamily r d θ)
    (fun i => (θ i).toMonoidHom) s (polarFamily_isChi r d θ hs) (polarFamily_parameter r d θ) X

include hr hV hξ in
theorem quadraticValues_compare :
    quadraticValues r θ hz A p c ξ x ∘ principalTestEquiv r (polarFamily_smooth r d θ) S =
      finiteGenuineValues r hz A p c (principalPairs r ∘ x) := by
  have hm : genuineMass (finiteCorrection ξ) x
      (fun k => (finiteCorrection ξ (x k) : ℂ) • c k) = c := by
    funext k
    rw [genuineMass, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  rw [quadraticValues, corrected_values_eq r (polarFamily_smooth r d θ) (finiteCorrection ξ)
    (correction_cancel r θ ξ w hV hr hξ), hm]

section
variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))
  (hu : ∀ i, u i ∉ normSubgroup (radicands r d i))
  (hν : ∀ i l h, CompatibleOrbits (μ i) (dt i) (ν i l h))

/-- The source expression uses only ordinary regular transfer and orbital measures. -/
def sourceExpansion (y : PureSource I S) : ℂ :=
  Finsupp.linearCombination ℂ (fun v => sample (finiteTest d W) y.2 v *
    regular μ dt (realLambda ∘ a) t (globalSamples r S d W) y.1 (index r v)) b +
  orbitalSum hz A (fun j e => finiteDistribution (p j e) y.2) y.1

include hs hr hV hξ hu hν hX in
theorem quadraticExpansion_source (y : PureSource I S) :
    quadraticExpansion r θ hz A p c a t ν ξ X x s b (.inl y.1, y.2) =
      sourceExpansion r hz A p a t b μ dt y := by
  have he : quadraticRows r θ a t ν ξ X s (.inl y.1, y.2) =
      genuineRows r (sample (finiteTest d W)) a t ν (principalPairs r ∘ X) (.inl y.1, y.2) :=
    congrFun (quadraticRows_compare r θ hs a t ν ξ X s w hV hr hξ) (.inl y.1, y.2)
  rw [quadraticExpansion, sourceExpansion, he]
  refine congrArg (· + orbitalSum hz A (fun j e => finiteDistribution (p j e) y.2) y.1)
    (congrArg (fun E => Finsupp.linearCombination ℂ E b) (funext fun v => ?_))
  apply congrArg (sample (finiteTest d W) y.2 v * ·)
  change root a t ν (globalSamples_regular r S d W) (roots ∘ (principalPairs r ∘ X))
    y.1 (index r v) = _
  rw [root_eq (globalSamples_regular r S d W) a t ν μ dt hu hν (roots ∘ (principalPairs r ∘ X))
    (fun i => (principalPairs_project r _).trans (hX i))]
  simp only [Function.comp_apply, principal_weight, Units.val_one, mul_one]
end

variable (π : H → J) (hx : ∀ k, atReal r (hilbertMap d (x k)) = z (π k))

include hs hr hV hξ hX hx in
theorem quadraticExpansion_target (g : Tests (radicands r d)) (y : SchwartzBruhat (Coordinates S)) :
    quadraticExpansion r θ hz A p c a t ν ξ X x s b (.inr (auxiliaryTuple r θ g), y) =
      torusExpansion r c b (z := z) π (g, y) := by
  let Y := (Sum.inr (α := I → groupTests) (transport (genuine _) g), y)
  change Finsupp.linearCombination ℂ
    ((quadraticRows r θ a t ν ξ X s ∘ principalTestEquiv r (polarFamily_smooth r d θ) S) Y) b +
    (quadraticValues r θ hz A p c ξ x ∘ principalTestEquiv r (polarFamily_smooth r d θ) S) Y = _
  rw [quadraticRows_compare r θ hs a t ν ξ X s w hV hr hξ,
    quadraticValues_compare r θ hz A p c ξ x w hV hr hξ, torusExpansion]
  congr 1
  · refine congrArg (fun E => Finsupp.linearCombination ℂ E b) (funext fun v => ?_)
    apply congrArg (sample (finiteTest d W) y v * ·)
    change read (genuine _) (transport (genuine _) g) (roots (principalPairs r (X (index r v)))) = _
    rw [read_transport, principalPairs_project, hX, principal_weight, Units.val_one, mul_one]
    rfl
  · change (∑ k, finiteDistribution (c k) y *
        read (genuine _) (transport (genuine _) g) (roots (principalPairs r (x k)))) =
      ∑ k, finiteDistribution (c k) y * ev g (z (π k))
    exact Finset.sum_congr rfl fun k _ => by
      rw [read_transport, principalPairs_project, hx, principal_weight, Units.val_one, mul_one]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
