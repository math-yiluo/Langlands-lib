import Langlands.Endoscopy.EllipticSL2.RealProductImage
import Langlands.Endoscopy.EllipticSL2.FinitePlaceTransfer

/-! # Simultaneous real and finite-place elliptic transfer on pure tests -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups Topology
open Filter MeasureTheory Langlands.HarmonicAnalysis Langlands.Global Langlands.Global.CompletionPadic

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I : Type*} (r : I ↪ RealPlace K)
  {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}

abbrev GroupTests (S : Finset (FinitePlace K)) := ∀ v : S, FiniteSheets.Source (padicField v.val)
abbrev TorusTests (d : K) (S : Finset (FinitePlace K)) :=
  ∀ v : S, FiniteSheets.Target (padicField v.val) (FiniteSheets.radicand v.val d)
abbrev Choices (d : K) (S : Finset (FinitePlace K)) :=
  ∀ v : S, FiniteSheets.Normalization (padicField v.val) (FiniteSheets.radicand v.val d)

abbrev Source (I : Type*) (S : Finset (FinitePlace K)) := (I → groupTests) × GroupTests S
abbrev Target (d : K) (S : Finset (FinitePlace K)) := Tests (radicands r d) × TorusTests d S

def finiteValue (g : TorusTests d S) (w : FinitePoints d S) : ℂ := ∏ v, g v (w v)

def invertFinite (e : S → Bool) (w : FinitePoints d S) : FinitePoints d S :=
  fun v => if e v then (w v)⁻¹ else w v

variable [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))]

theorem finiteValue_continuous :
    LocalContinuous (d := d) (W := W) (fun g : TorusTests d S => fun w => finiteValue g w.val) := by
  intro g w
  apply tendsto_finsetProd
  intro v _
  apply FiniteSheets.tendsto_eval_atPlace v.val d (g v) (y := fun u : LocalRow d W => u.val v)
  exact ((continuous_apply v).tendsto (rowCoords w)).comp tendsto_comap

def finiteEven (g : TorusTests d S) : TorusTests d S := fun v => FiniteSheets.evenPart (g v)

theorem finiteValue_even [DecidableEq (↥S)] (g : TorusTests d S) (w : FinitePoints d S) :
    finiteValue (finiteEven g) w =
      ∑ e : S → Bool, (∏ _v : S, (1 / 2 : ℂ)) * finiteValue g (invertFinite e w) := by
  let F (v : S) (b : Bool) := (1 / 2 : ℂ) * g v (if b then (w v)⁻¹ else w v)
  calc
    _ = ∏ v, ∑ b, F v b := by
      refine Finset.prod_congr rfl fun v _ => ?_
      change (g v (w v) + g v (w v)⁻¹) / 2 = _
      simp only [F, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
      ring
    _ = _ := by
      rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun e _ => Finset.prod_mul_distrib

variable (N : Choices d S)

def finiteTransfer (f : GroupTests S) : TorusTests d S := fun v => (N v).transfer (f v)

theorem finiteValue_transfer (f : GroupTests S) (w : FinitePoints d S) (e : S → Bool) :
    finiteValue (finiteTransfer N f) (invertFinite e w) = finiteValue (finiteTransfer N f) w := by
  refine Finset.prod_congr rfl fun v _ => ?_
  unfold invertFinite
  split
  · exact (N v).transfer_inv _ _
  · rfl

section Local
open Langlands.LocalField
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}
private local instance (E : PadicField.{0} p) : TopologicalSpace E.Carrier :=
  E.canonicalTopologicalData.topology
private local instance : MeasurableSpace (SL(2, F.Carrier)) := borel _
private local instance : BorelSpace (SL(2, F.Carrier)) := ⟨rfl⟩

/-- Use the Borel structure of the canonical p-adic topology defining the tests. -/
def SameLocalIntegrals {b : F.Carrier} (M : FiniteSheets.Normalization F b)
    (f f₀ : FiniteSheets.Source F) : Prop :=
  SameEllipticIntegrals M.dg f f₀
end Local

/-- Fix the regular stable elliptic integrals at every selected finite place. -/
def SameFiniteIntegrals (f f₀ : GroupTests S) : Prop :=
  ∀ v : S, SameLocalIntegrals (N v) (f v) (f₀ v)

theorem exists_finiteSource (f₀ : GroupTests S) :
    ∃ s : TorusTests d S → GroupTests S, ∀ g,
      SameFiniteIntegrals N (s g) f₀ ∧ finiteTransfer N (s g) = finiteEven g := by
  choose s hs using fun v : S => (N v).exists_evenSource (f₀ v)
  exact ⟨fun g v => s v (g v), fun g =>
    ⟨fun v => (hs v (g v)).1, funext fun v => (hs v (g v)).2⟩⟩

variable [∀ i, Fact (¬ IsSquare (radicands r d i))]
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))

/-- Apply the real transfer and the actual p-adic operators to a pure test. -/
def transferPair (y : Source I S) : Target r d S :=
  (transfer μ dt (realLambda ∘ a) t y.1, finiteTransfer N y.2)

theorem exists_evenSource [∀ i, (dt i).IsHaarMeasure] (f₀ : GroupTests S) :
    ∃ s : Target r d S → Source I S, ∀ y,
      SameFiniteIntegrals N (s y).2 f₀ ∧
      transferPair r N a t μ dt (s y) = ((fun i => evenPart (y.1 i)), finiteEven y.2) := by
  obtain ⟨s,hs⟩ := exists_finiteSource N f₀
  have h (i : I) (g : torusTests (radicands r d i)) :
      ∃ f, realTransfer (a i) (μ i) (dt i) (t i) f = evenPart g :=
    (mem_range_realTransfer (a i) (μ i) (dt i) (t i) _).mpr (evenPart_inv g)
  choose f hf using h
  exact ⟨fun y => (fun i => f i (y.1 i), s y.2), fun y =>
    ⟨(hs y.2).1, Prod.ext (funext fun i => hf i (y.1 i)) (hs y.2).2⟩⟩

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
