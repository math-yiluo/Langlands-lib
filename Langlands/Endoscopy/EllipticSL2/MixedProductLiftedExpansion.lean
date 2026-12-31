import Langlands.Endoscopy.EllipticSL2.MixedProductComparison
import Langlands.Endoscopy.EllipticSL2.RealProductLiftedExpansion

/-! # Lifts of regular and singular masses for mixed products -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global Langlands.Global.CompletionPadic

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I J H : Type*}
  {r : I ↪ RealPlace K} {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  {Y P : I → Type} {D : ∀ i, Presentation (radicands r d i) (Y i) (P i)}
  {z : J → Points (radicands r d)} {π : H → J}

theorem twistMass_support (q : LocalRow d W → ℂˣ) (c : LocalRow d W →₀ ℂ) :
    (twistMass q c).support = c.support := by
  ext w
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, twistMass_apply, mul_ne_zero_iff]
  exact ⟨And.left, fun h => ⟨h, (q w).ne_zero⟩⟩

theorem twistMass_inv (q : LocalRow d W → ℂˣ) (c : LocalRow d W →₀ ℂ) :
    twistMass q (twistMass q⁻¹ c) = c := by
  ext w
  rw [twistMass_apply, twistMass_apply, Pi.inv_apply, mul_assoc, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, mul_one]

/-- For a singular term the finite tuple need not come from a global point.
Both the real and finite lifts may depend on that tuple. -/
structure Lifts (r : I ↪ RealPlace K) {d : K} {S : Finset (FinitePlace K)}
    (W : Set (Coordinates S)) [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))]
    (D : ∀ i, Presentation (radicands r d i) (Y i) (P i))
    (z : J → Points (radicands r d)) (π : H → J) where
  σ : Sheets d W
  τ : globalSamples r S d W → ∀ i, P i
  hτ : ∀ v, project D (τ v) = v.val
  κ : H → LocalRow d W → ∀ i, P i
  hκ : ∀ k w, project D (κ k w) = z (π k)
  η : H → ∀ w : LocalRow d W, ∀ v : S, FiniteSheets.Sheet (padicField v.val)
    (d := FiniteSheets.radicand v.val d) (w.val v)

namespace Lifts
variable [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))]
  [Fintype I] (B : Lifts r W D z π)

def regularWeight (v : Row d W) : ℂˣ := sheetWeight B.σ v * weight D (B.τ (index r v))

def centralWeight (k : H) (w : LocalRow d W) : ℂˣ :=
  (∏ v : S, (B.η k w v).weight) * weight D (B.κ k w)

def centralMass (c : H → LocalRow d W →₀ ℂ) (k : H) := twistMass (B.centralWeight k) (c k)

theorem centralMass_surjective : Function.Surjective B.centralMass := by
  intro c
  exact ⟨fun k => twistMass (B.centralWeight k)⁻¹ (c k), funext fun k => twistMass_inv _ _⟩

def centralRead (y : LiftedTarget d Y S) (k : H) (w : LocalRow d W) : ℂ :=
  (∏ v : S, FiniteSheets.Sheet.read (y.2 v) (B.η k w v)) * read D y.1 (B.κ k w)

omit [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))] in
private theorem read_eq (y : LiftedTarget d Y S) (x : ∀ i, P i) :
    read D y.1 x = ev (down r D S y).1 (project D x) * (weight D x : ℂ) := by
  change _ = ev ((transport D).symm y.1) (project D x) * _
  simpa only [Equiv.apply_symm_apply] using read_transport D ((transport D).symm y.1) x

theorem centralRead_eq (y : LiftedTarget d Y S) (k : H) (w : LocalRow d W) :
    B.centralRead y k w =
      finiteValue (down r D S y).2 w.val * ev (down r D S y).1 (z (π k)) *
        (B.centralWeight k w : ℂ) := by
  simp only [centralRead, FiniteSheets.Sheet.read_eq, Finset.prod_mul_distrib,
    read_eq y, B.hκ, centralWeight, Units.val_mul, Units.coe_prod]
  rw [mul_mul_mul_comm]
  rfl

theorem targetRow_eq (y : LiftedTarget d Y S) (v : Row d W) :
    targetRow r D B.σ B.τ y v = rows r d W (down r D S y) v * (B.regularWeight v : ℂ) := by
  rw [targetRow, finiteRead_eq, read_eq y, B.hτ, regularWeight, Units.val_mul, mul_mul_mul_comm]
  rfl

variable [Fintype H] (b : Row d W →₀ ℂ) (c : H → LocalRow d W →₀ ℂ)

def targetExpansion (y : LiftedTarget d Y S) : ℂ :=
  Finsupp.linearCombination ℂ (targetRow r D B.σ B.τ y) b +
    ∑ k, Finsupp.linearCombination ℂ (B.centralRead y k) (c k)

theorem targetExpansion_eq : B.targetExpansion b c =
    expansion r π (B.centralMass c) (scaleRegularMass B.regularWeight b) z ∘ down r D S := by
  funext y
  simp only [targetExpansion, expansion, distribution, Function.comp_apply, mass, centralMass,
    Finsupp.linearCombination_apply, Finsupp.sum, scaleRegularMass_support, twistMass_support]
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [B.targetRow_eq, scaleRegularMass_apply, smul_eq_mul, smul_eq_mul]
    ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [B.centralRead_eq, twistMass_apply, smul_eq_mul, smul_eq_mul]
    ring

variable [∀ i, Fact (¬ IsSquare (radicands r d i))]
  {N : Choices d S} (O : Quotients N) (R : (I → groupTests) → globalSamples r S d W → ℂ)
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) (dt : ∀ i, Measure (Torus (radicands r d i)))

def RealFormula : Prop := ∀ f v, R f v =
  regular μ dt (realLambda ∘ a) t (globalSamples r S d W) f v * (weight D (B.τ v) : ℂ)

variable (hR : B.RealFormula R a t μ dt)

omit [Fintype H] in
include hR in
theorem sourceRow_eq (x : Source I S) (v : Row d W) :
    sourceRow r O B.σ R x v = groupRows r N a t μ dt W x v * (B.regularWeight v : ℂ) := by
  rw [sourceRow, finiteOrbital_eq, hR x.1, regularWeight, Units.val_mul, mul_mul_mul_comm]
  rfl

variable [DecidableEq I] [Fintype J] (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) (p : J → (I → Bool) → LocalRow d W →₀ ℂ)

def sourceExpansion (x : Source I S) : ℂ :=
  Finsupp.linearCombination ℂ (sourceRow r O B.σ R x) b +
    orbitalSum hz A (fun j e => mass (p j e) (finiteTransfer N x.2)) x.1

omit [Fintype H] in
include hR in
theorem sourceExpansion_eq : B.sourceExpansion b O R hz A p =
    orbitalExpansion r (scaleRegularMass B.regularWeight b) N a t μ dt hz A p := by
  funext x
  simp only [sourceExpansion, orbitalExpansion, Finsupp.linearCombination_apply,
    Finsupp.sum, scaleRegularMass_support]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [B.sourceRow_eq O R a t μ dt hR, scaleRegularMass_apply, smul_eq_mul, smul_eq_mul]
  ring

variable [BorelSpace (SL(2, ℝ))] [∀ i, (μ i).IsHaarMeasure]
  [DecidableEq J] [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)
  (hp : CalibratedOrbits r a t μ dt π hz A p (B.centralMass c))

include hW hp hR in
theorem agreement_iff_expansions (l : Source I S →₀ ℂ) (q : LiftedTarget d Y S →₀ ℂ) :
    LiftedAgreement r D O B.σ R B.τ l q ↔
      ∀ b : Row d W →₀ ℂ, Finsupp.linearCombination ℂ (B.sourceExpansion b O R hz A p) l =
        Finsupp.linearCombination ℂ (B.targetExpansion b c) q := by
  rw [liftedAgreement_iff r D O B.σ R B.τ a t l μ dt B.hτ hR,
    regularAgreement_iff_expansions r π (B.centralMass c) N a t μ dt hz A p hp hW]
  simp only [Finsupp.linearCombination_mapDomain, B.targetExpansion_eq,
    B.sourceExpansion_eq _ O R a t μ dt hR]
  exact ⟨fun h b' => h _, fun h b' => by
    simpa only [scaleRegularMass_inv] using h (scaleRegularMass B.regularWeight⁻¹ b')⟩

end Lifts
end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
