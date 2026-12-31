import Langlands.Endoscopy.EllipticSL2.MixedProductCoordinates

/-! # Regular and singular expansions of mixed products -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I J H : Type*} (r : I ↪ RealPlace K)
  {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}

/-- Evaluate a finite distribution on an actual product of local torus tests. -/
def mass (c : LocalRow d W →₀ ℂ) (g : TorusTests d S) : ℂ :=
  Finsupp.linearCombination ℂ (fun w : LocalRow d W => finiteValue g w.val) c

variable [Fintype I] [Fintype H] {z : J → Points (radicands r d)}
  (π : H → J) (c : H → LocalRow d W →₀ ℂ) (b : Row d W →₀ ℂ)

def expansion (z : J → Points (radicands r d)) (y : Target r d S) : ℂ :=
  Finsupp.linearCombination ℂ (rows r d W y) b +
    distribution (z ∘ π) (fun k => mass (c k) y.2) y.1

variable [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))]

def ambientTarget (y : Target r d S) : PureTorus r d S := (y.1, ambient y.2)

omit [Fintype I] in
theorem mass_eq (c : LocalRow d W →₀ ℂ) (g : TorusTests d S) :
    mass c g = finiteDistribution c (ambient g) := by
  apply congrArg (fun E => Finsupp.linearCombination ℂ E c)
  funext w
  exact (ambient_apply g w.val).symm

theorem rows_eq_ambient :
    rows r d W = torusRows r d W ∘ ambientTarget r := by
  funext y v
  exact congrArg (· * ev y.1 (realPart r v)) (ambient_apply y.2 (localize v).val).symm

theorem expansion_eq_ambient :
    expansion r π c b z = torusExpansion r c b (z := z) π ∘ ambientTarget r := by
  funext y
  rw [expansion, rows_eq_ambient]
  simp only [mass_eq]
  rfl

variable [∀ i, Fact (¬ IsSquare (radicands r d i))]

theorem expansion_interpolates [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W) :
    Interpolates (rows r d W) (expansion r π c b z) := by
  rw [rows_eq_ambient, expansion_eq_ambient]
  exact (torusExpansion_interpolates r hW π c b (z := z)).precomp _

variable (N : Choices d S) (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))]
  [BorelSpace (SL(2, ℝ))] [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))

/-- Transfer the finite factors and extend the resulting product to ambient coordinates. -/
def ambientSource (y : Source I S) : PureSource I S :=
  (y.1, ambient (finiteTransfer N y.2))

theorem groupRows_eq_ambient :
    groupRows r N a t μ dt W = Arithmetic.groupRows r a t μ dt W ∘ ambientSource N := by
  rw [groupRows_eq, rows_eq_ambient, Arithmetic.groupRows_eq]
  rfl

theorem regularAgreement_iff_ambient (l : Source I S →₀ ℂ) (q : Target r d S →₀ ℂ) :
    RegularAgreement r N a t μ dt W l q ↔ Arithmetic.RegularAgreement r a t μ dt W
      (l.mapDomain (ambientSource N)) (q.mapDomain (ambientTarget r)) := by
  rw [RegularAgreement, Arithmetic.RegularAgreement, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_mapDomain, groupRows_eq_ambient, rows_eq_ambient]

variable [DecidableEq I] [Fintype J]
  (hz : ∀ j i, (z j i).val.val.im = 0) (A : Measures hz)
  (p : J → (I → Bool) → LocalRow d W →₀ ℂ)

/-- Weighted real Jordan orbits with coefficients evaluated on the transferred finite product. -/
def orbitalExpansion (y : Source I S) : ℂ :=
  Finsupp.linearCombination ℂ (groupRows r N a t μ dt W y) b +
    orbitalSum hz A (fun j e => mass (p j e) (finiteTransfer N y.2)) y.1

theorem orbitalExpansion_eq_ambient :
    orbitalExpansion r b N a t μ dt hz A p =
      sourceExpansion r hz A p a t b μ dt ∘ ambientSource N := by
  funext y
  rw [orbitalExpansion, groupRows_eq_ambient]
  simp only [mass_eq]
  rfl

variable [DecidableEq J] (hp : CalibratedOrbits r a t μ dt π hz A p c)

include hp in
theorem orbitalExpansion_eq_transfer :
    orbitalExpansion r b N a t μ dt hz A p =
      expansion r π c b z ∘ transferPair r N a t μ dt := by
  rw [orbitalExpansion_eq_ambient, expansion_eq_ambient,
    sourceExpansion_eq_transferred r a t μ dt π c b hz A p hp]
  rfl

include hp in
theorem regularAgreement_iff_expansions [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)
    (l : Source I S →₀ ℂ) (q : Target r d S →₀ ℂ) :
    RegularAgreement r N a t μ dt W l q ↔
      ∀ b : Row d W →₀ ℂ, Finsupp.linearCombination ℂ (orbitalExpansion r b N a t μ dt hz A p) l =
        Finsupp.linearCombination ℂ (expansion r π c b z) q := by
  rw [regularAgreement_iff_ambient,
    Arithmetic.regularAgreement_iff_expansions r a t μ dt _ _ π c hz A p hp hW]
  simp only [Finsupp.linearCombination_mapDomain, orbitalExpansion_eq_ambient, expansion_eq_ambient]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
