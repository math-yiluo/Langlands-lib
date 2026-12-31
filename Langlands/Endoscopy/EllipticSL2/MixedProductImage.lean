import Langlands.Endoscopy.EllipticSL2.MixedProductTransfer

/-! # The image of mixed elliptic transfer on finite sums -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I : Type*} (r : I ↪ RealPlace K)
  {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)} [Fintype I]

/-- Evaluate all local factors, allowing singular components at arbitrary places. -/
def value (q : Target r d S →₀ ℂ) (w : FinitePoints d S) (z : Points (radicands r d)) : ℂ :=
  Finsupp.linearCombination ℂ (fun y : Target r d S => finiteValue y.2 w * ev y.1 z) q

def rows (d : K) (W : Set (Coordinates S)) (y : Target r d S) (v : Row d W) : ℂ :=
  finiteValue y.2 (localize v).val * ev y.1 (realPart r v)

theorem value_localize (q : Target r d S →₀ ℂ) (v : Row d W) :
    value r q (localize v).val (realPart r v) = Finsupp.linearCombination ℂ (rows r d W) q v := by
  simp only [value, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, rows]

/-- The part of the local product sampled by the window is stable under all finite inversions. -/
def StableWindow (d : K) (W : Set (Coordinates S)) : Prop :=
  ∀ (w : LocalRow d W) (e : S → Bool), localCoords (invertFinite e w.val) ∈ W

theorem stableWindow_univ : StableWindow d (Set.univ : Set (Coordinates S)) :=
  fun _ _ => Set.mem_univ _

def Invariant (W : Set (Coordinates S)) (q : Target r d S →₀ ℂ) : Prop :=
  ∀ (w : LocalRow d W) (z : Points (radicands r d)) (e : S → Bool) (b : I → Bool),
    value r q (invertFinite e w.val) (invertAt b z) = value r q w.val z

variable [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]

theorem rows_eq_iff [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)
    (q q' : Target r d S →₀ ℂ) :
    Finsupp.linearCombination ℂ (rows r d W) q = Finsupp.linearCombination ℂ (rows r d W) q' ↔
      ∀ (w : LocalRow d W) (z : Points (radicands r d)), value r q w.val z = value r q' w.val z := by
  constructor
  · intro h w z
    have hi : Interpolates (rows r d W) (fun y : Target r d S =>
        finiteValue y.2 w.val * ev y.1 z) :=
      interpolate_factor r hW _ (sample_continuous _ finiteValue_continuous) id z
        (interpolate_local _ finiteValue_continuous hW w)
    exact hi.finiteSums.eq h
  · intro h
    funext v
    rw [← value_localize, ← value_localize]
    exact h _ _

variable (N : Choices d S) (a t : I → ℝˣ)
  [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))

def groupRows (W : Set (Coordinates S)) (y : Source I S) (v : Row d W) : ℂ :=
  finiteValue (finiteTransfer N y.2) (localize v).val *
    regular μ dt (realLambda ∘ a) t (globalSamples r S d W) y.1 (index r v)

theorem groupRows_eq : groupRows r N a t μ dt W = rows r d W ∘ transferPair r N a t μ dt := by
  funext y v
  apply congrArg (finiteValue (finiteTransfer N y.2) (localize v).val * ·)
  exact Finset.prod_congr rfl fun i _ =>
    (testTransfer_regular (μ i) (dt i) _ _ _ (realPart_regular r v i)).symm

def RegularAgreement (W : Set (Coordinates S)) (l : Source I S →₀ ℂ)
    (q : Target r d S →₀ ℂ) : Prop :=
  Finsupp.linearCombination ℂ (groupRows r N a t μ dt W) l =
    Finsupp.linearCombination ℂ (rows r d W) q

theorem regularAgreement_iff_value [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)
    (l : Source I S →₀ ℂ) (q : Target r d S →₀ ℂ) :
    RegularAgreement r N a t μ dt W l q ↔
      ∀ (w : LocalRow d W) (z : Points (radicands r d)),
        value r (l.mapDomain (transferPair r N a t μ dt)) w.val z = value r q w.val z := by
  rw [RegularAgreement, groupRows_eq, ← Finsupp.linearCombination_mapDomain, rows_eq_iff r hW]

theorem value_transfer_inv (l : Source I S →₀ ℂ) (w : FinitePoints d S)
    (z : Points (radicands r d)) (e : S → Bool) (b : I → Bool) :
    value r (l.mapDomain (transferPair r N a t μ dt)) (invertFinite e w) (invertAt b z) =
      value r (l.mapDomain (transferPair r N a t μ dt)) w z := by
  rw [value, value, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain]
  apply congrArg (fun E => Finsupp.linearCombination ℂ E l)
  funext y
  simp only [Function.comp_apply, transferPair, finiteValue_transfer]
  refine congrArg (finiteValue (finiteTransfer N y.2) w * ·) ?_
  apply Finset.prod_congr rfl
  intro i _
  unfold invertAt
  split
  · exact testTransfer_inv (μ i) (dt i) _ _ _ _
  · rfl

theorem invariant_of_agreement [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)
    (hS : StableWindow d W) {l : Source I S →₀ ℂ} {q : Target r d S →₀ ℂ}
    (h : RegularAgreement r N a t μ dt W l q) : Invariant r W q := by
  have hv := (regularAgreement_iff_value r N a t μ dt hW l q).mp h
  intro w z e b
  rw [← hv ⟨_, hS w e⟩ (invertAt b z), ← hv w z]
  exact value_transfer_inv r N a t μ dt l w.val z e b

variable [∀ i, (dt i).IsHaarMeasure]

theorem exists_averagedSource [DecidableEq I] [DecidableEq (↥S)] (f₀ : GroupTests S) :
    ∃ s : Target r d S → Source I S, (∀ y, SameFiniteIntegrals N (s y).2 f₀) ∧
    ∀ (q : Target r d S →₀ ℂ) (w : FinitePoints d S) (z : Points (radicands r d)),
      value r ((q.mapDomain s).mapDomain (transferPair r N a t μ dt)) w z =
        ∑ b : I → Bool, (∏ _i : I, (1 / 2 : ℂ)) *
          ∑ e : S → Bool, (∏ _v : S, (1 / 2 : ℂ)) * value r q (invertFinite e w) (invertAt b z) := by
  obtain ⟨s, hs⟩ := exists_evenSource r N a t μ dt f₀
  refine ⟨s, fun y => (hs y).1, fun q w z => ?_⟩
  rw [value, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain]
  simp only [value, Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply,
    fun y => (hs y).2, ev_evenPart, finiteValue_even, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun y _ => by ring

omit [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))] in
private theorem weight_sum (J : Type*) [Fintype J] [DecidableEq J] :
    (∑ _e : J → Bool, ∏ _i : J, (1 / 2 : ℂ)) = 1 := by
  rw [← Fintype.prod_sum (fun (_i : J) (_b : Bool) => (1 / 2 : ℂ))]
  apply Finset.prod_eq_one
  intro i _
  norm_num [Fintype.sum_bool]

variable [Nonempty I] [Fact (¬ IsSquare d)]

theorem exists_uniformSource (f₀ : GroupTests S) :
    ∃ s : Target r d S → Source I S, (∀ y, SameFiniteIntegrals N (s y).2 f₀) ∧
      ∀ W : Set (Coordinates S), IsOpen W → StableWindow d W → ∀ q : Target r d S →₀ ℂ,
        RegularAgreement r N a t μ dt W (q.mapDomain s) q ↔ Invariant r W q := by
  classical
  obtain ⟨s, hs, he⟩ := exists_averagedSource r N a t μ dt f₀
  refine ⟨s, hs, fun W hW hS q =>
    ⟨invariant_of_agreement r N a t μ dt hW hS, fun h => ?_⟩⟩
  apply (regularAgreement_iff_value r N a t μ dt hW _ _).mpr
  intro w z
  rw [he]
  simp_rw [h w z, ← Finset.sum_mul, weight_sum, one_mul]

theorem exists_regularAgreement_iff (hW : IsOpen W) (hS : StableWindow d W)
    (q : Target r d S →₀ ℂ) :
    (∃ l, RegularAgreement r N a t μ dt W l q) ↔ Invariant r W q := by
  constructor
  · rintro ⟨l, hl⟩
    exact invariant_of_agreement r N a t μ dt hW hS hl
  · intro h
    obtain ⟨s, _, hs⟩ := exists_uniformSource r N a t μ dt (fun _ => 0)
    exact ⟨q.mapDomain s, (hs W hW hS q).mpr h⟩

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
