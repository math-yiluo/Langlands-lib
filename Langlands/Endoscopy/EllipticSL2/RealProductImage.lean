import Langlands.Endoscopy.EllipticSL2.RealProductTorusMatching
import Langlands.Endoscopy.EllipticSL2.RealImage

/-! # Image of transfer for sums of real products with a finite test -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups ContDiff
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology
attribute [local instance] torus_compact

/-- The inversion average on a single real ellipse. -/
def evenPart {d : ℝ} [Fact (¬ IsSquare d)] (g : torusTests d) : torusTests d := by
  refine ⟨fun z => (g.val z + g.val z⁻¹) / 2, HasCompactSupport.of_compactSpace _, ?_⟩
  obtain ⟨G,hG,h⟩ := g.property.2
  refine ⟨fun p => (G p + G (p.1,-p.2)) / 2,
    (hG.add (hG.comp (contDiff_fst.prodMk contDiff_snd.neg))).div_const 2, ?_⟩
  funext z
  rw [← h]
  simp only [Function.comp_apply, torus_inv_val, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
    zero_mul, add_zero]

theorem evenPart_inv {d : ℝ} [Fact (¬ IsSquare d)] (g : torusTests d) (z : Torus d) :
    (evenPart g).val z⁻¹ = (evenPart g).val z := by
  change (g.val z⁻¹ + g.val (z⁻¹)⁻¹) / 2 = (g.val z + g.val z⁻¹) / 2
  rw [inv_inv, add_comm]

variable {I : Type*} {D : I → ℝ}

/-- Invert precisely the coordinates selected by `e`. -/
def invertAt (e : I → Bool) (z : Points D) : Points D := fun i => if e i then (z i)⁻¹ else z i

theorem ev_evenPart [Fintype I] [DecidableEq I] [∀ i, Fact (¬ IsSquare (D i))]
    (g : Tests D) (z : Points D) :
    ev (fun i => evenPart (g i)) z =
      ∑ e : I → Bool, (∏ _i : I, (1 / 2 : ℂ)) * ev g (invertAt e z) := by
  let F (i : I) (b : Bool) := (1 / 2 : ℂ) * (g i).val (if b then (z i)⁻¹ else z i)
  calc
    _ = ∏ i, ∑ b, F i b := by
      refine Finset.prod_congr rfl fun i _ => ?_
      change ((g i).val (z i) + (g i).val (z i)⁻¹) / 2 = _
      simp only [F, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
      ring
    _ = _ := by
      rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun e _ => Finset.prod_mul_distrib

namespace Arithmetic
open Cone

variable {K : Type} [Field K] [NumberField K] (r : I ↪ RealPlace K)
  {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)} [Fintype I]

/-- Evaluation of a formal sum on all local tuples in the sampling region. -/
def torusValue (q : PureTorus r d S →₀ ℂ) (w : LocalRow d W) (z : Points (radicands r d)) : ℂ :=
  Finsupp.linearCombination ℂ (fun y : PureTorus r d S => finiteTest d W y.2 w * ev y.1 z) q

theorem torusValue_localize (q : PureTorus r d S →₀ ℂ) (v : Row d W) :
    torusValue r q (localize v) (realPart r v) = Finsupp.linearCombination ℂ (torusRows r d W) q v := by
  simp only [torusValue, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, torusRows, sample]

variable [∀ i, Fact (¬ IsSquare (radicands r d i))]
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))

theorem torusValue_transfer_inv (l : PureSource I S →₀ ℂ) (w : LocalRow d W)
    (z : Points (radicands r d)) (e : I → Bool) :
    torusValue r (l.mapDomain (torusPair r a t μ dt)) w (invertAt e z) =
      torusValue r (l.mapDomain (torusPair r a t μ dt)) w z := by
  rw [torusValue, torusValue, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_mapDomain]
  apply congrArg (fun E => Finsupp.linearCombination ℂ E l)
  funext y
  refine congrArg (finiteTest d W y.2 w * ·) ?_
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : e i = true
  · rw [invertAt, ite_eq_left h]
    exact testTransfer_inv (μ i) (dt i) _ _ _ _
  · rw [invertAt, ite_eq_right h]

section
variable [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)

include hW in
theorem regularAgreement_iff_torusValue (l : PureSource I S →₀ ℂ) (q : PureTorus r d S →₀ ℂ) :
    RegularAgreement r a t μ dt W l q ↔ ∀ (w : LocalRow d W) (z : Points (radicands r d)),
      torusValue r (l.mapDomain (torusPair r a t μ dt)) w z = torusValue r q w z := by
  have he := regularAgreement_mapDomain r a t μ dt l (W := W)
  constructor
  · intro h w z
    have hi : Interpolates (torusRows r d W) (fun y : PureTorus r d S =>
        finiteTest d W y.2 w * ev y.1 z) :=
      interpolate_factor r hW _ (sample_continuous _ finiteTest_continuous) id z
        (interpolate_local _ finiteTest_continuous hW w)
    exact hi.finiteSums.eq (Eq.trans (Eq.symm he) h)
  · intro h
    refine Eq.trans he ?_
    funext v
    rw [← torusValue_localize, ← torusValue_localize]
    exact h _ _
end

variable [∀ i, (dt i).IsHaarMeasure]

omit [Fintype I] in
theorem exists_evenSource : ∃ s : PureTorus r d S → PureSource I S, ∀ y,
    torusPair r a t μ dt (s y) = ((fun i => evenPart (y.1 i)), y.2) := by
  have h (i : I) (g : torusTests (radicands r d i)) :
      ∃ f, realTransfer (a i) (μ i) (dt i) (t i) f = evenPart g :=
    (mem_range_realTransfer (a i) (μ i) (dt i) (t i) _).mpr (evenPart_inv g)
  choose f hf using h
  refine ⟨fun y => (fun i => f i (y.1 i), y.2), fun y => Prod.ext ?_ rfl⟩
  exact funext fun i => hf i (y.1 i)

theorem exists_averagedSource [DecidableEq I] : ∃ s : PureTorus r d S → PureSource I S,
    ∀ (W : Set (Coordinates S)) (q : PureTorus r d S →₀ ℂ)
      (w : LocalRow d W) (z : Points (radicands r d)),
      torusValue r ((q.mapDomain s).mapDomain (torusPair r a t μ dt)) w z =
        ∑ e : I → Bool, (∏ _i : I, (1 / 2 : ℂ)) * torusValue r q w (invertAt e z) := by
  obtain ⟨s, hs⟩ := exists_evenSource r a t μ dt (S := S)
  refine ⟨s, fun W q w z => ?_⟩
  rw [torusValue, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain]
  simp only [torusValue, Finsupp.linearCombination_apply,
    Finsupp.sum, Function.comp_apply, hs, ev_evenPart, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun y _ => by ring

variable [Nonempty I] [Fact (¬ IsSquare d)]

theorem exists_uniformSource : ∃ s : PureTorus r d S → PureSource I S,
    ∀ W : Set (Coordinates S), IsOpen W → ∀ q : PureTorus r d S →₀ ℂ,
    RegularAgreement r a t μ dt W (q.mapDomain s) q ↔
      ∀ (w : LocalRow d W) (z : Points (radicands r d)) (e : I → Bool),
        torusValue r q w (invertAt e z) = torusValue r q w z := by
  classical
  obtain ⟨s, hs⟩ := exists_averagedSource r a t μ dt (S := S)
  refine ⟨s, fun W hW q => ?_⟩
  constructor
  · intro hl w z e
    have h := (regularAgreement_iff_torusValue r a t μ dt hW _ q).mp hl
    rw [← h, ← h]
    exact torusValue_transfer_inv r a t μ dt _ w z e
  · intro h
    apply (regularAgreement_iff_torusValue r a t μ dt hW _ _).mpr
    intro w z
    rw [hs]
    simp_rw [h w z, ← Finset.sum_mul]
    have hn : (∑ _e : I → Bool, ∏ _i : I, (1 / 2 : ℂ)) = 1 := by
      rw [← Fintype.prod_sum (fun (_i : I) (_b : Bool) => (1 / 2 : ℂ))]
      apply Finset.prod_eq_one
      intro i _
      norm_num [Fintype.sum_bool]
    rw [hn, one_mul]

theorem exists_regularAgreement_iff (hW : IsOpen W) (q : PureTorus r d S →₀ ℂ) :
    (∃ l, RegularAgreement r a t μ dt W l q) ↔
      ∀ (w : LocalRow d W) (z : Points (radicands r d)) (e : I → Bool),
        torusValue r q w (invertAt e z) = torusValue r q w z := by
  constructor
  · rintro ⟨l, hl⟩ w z e
    have h := (regularAgreement_iff_torusValue r a t μ dt hW l q).mp hl
    rw [← h, ← h]
    exact torusValue_transfer_inv r a t μ dt l w z e
  · intro h
    obtain ⟨s, hs⟩ := exists_uniformSource r a t μ dt (S := S)
    exact ⟨q.mapDomain s, (hs W hW q).mpr h⟩

end Arithmetic
end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows
