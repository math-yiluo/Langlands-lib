import Langlands.Endoscopy.EllipticSL2.MixedProductConorm
import Langlands.Endoscopy.EllipticSL2.FinitePlaceOrbits

/-! # Finite-place orbit quotients in mixed elliptic transfer -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global Langlands.Global.CompletionPadic
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I J H : Type*}
  (r : I ↪ RealPlace K) {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}

theorem localize_regular (u : Row d W) (v : S) : ((localize u).val v).val.val.im ≠ 0 :=
  (map_ne_zero (algebraMap K (FiniteCompletion K v.val))).mpr u.property.1

abbrev Quotients (N : Choices d S) := ∀ v : S, FiniteSheets.Orbits (N v)

variable [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))]

theorem quotients_nonempty (N : Choices d S) : Nonempty (Quotients N) :=
  ⟨fun v => Classical.choice (FiniteSheets.orbits_nonempty (N v))⟩

/-- Choose a presentation and a lift independently at each finite place and row. -/
abbrev Sheets (d : K) (W : Set (Coordinates S))
    [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))] :=
  ∀ u : Row d W, ∀ v : S, FiniteSheets.Sheet (padicField v.val)
    (d := FiniteSheets.radicand v.val d) ((localize u).val v)

variable {N : Choices d S} (O : Quotients N) (σ : Sheets d W)

def sheetWeight (u : Row d W) : ℂˣ := ∏ v : S, (σ u v).weight

def finiteRead (g : TorusTests d S) (u : Row d W) : ℂ :=
  ∏ v : S, FiniteSheets.Sheet.read (g v) (σ u v)

def finiteOrbital (f : GroupTests S) (u : Row d W) : ℂ :=
  ∏ v : S, FiniteSheets.Sheet.orbital (O v) (f v) (localize_regular u v) (σ u v)

theorem finiteRead_eq (g : TorusTests d S) (u : Row d W) :
    finiteRead σ g u = finiteValue g (localize u).val * (sheetWeight σ u : ℂ) := by
  simp only [finiteRead, FiniteSheets.Sheet.read_eq, Finset.prod_mul_distrib,
    finiteValue, sheetWeight, Units.coe_prod]

theorem finiteOrbital_eq (f : GroupTests S) (u : Row d W) :
    finiteOrbital O σ f u = finiteValue (finiteTransfer N f) (localize u).val *
      (sheetWeight σ u : ℂ) := by
  rw [← finiteRead_eq]
  exact Finset.prod_congr rfl fun v _ => FiniteSheets.Sheet.orbital_eq_read _ _ _ _

/-- A common, nonvanishing row multiplier cancels even for unrelated test supports. -/
theorem cancel_rows {X Y U : Type*} {R R₀ : X → U → ℂ} {T T₀ : Y → U → ℂ}
    (w : U → ℂˣ) (hR : ∀ x u, R x u = R₀ x u * (w u : ℂ))
    (hT : ∀ y u, T y u = T₀ y u * (w u : ℂ)) (l : X →₀ ℂ) (q : Y →₀ ℂ) :
    Finsupp.linearCombination ℂ R l = Finsupp.linearCombination ℂ T q ↔
      Finsupp.linearCombination ℂ R₀ l = Finsupp.linearCombination ℂ T₀ q := by
  rw [funext_iff, funext_iff (f := Finsupp.linearCombination ℂ R₀ l)]
  apply forall_congr' fun u => ?_
  conv_rhs => rw [← mul_left_inj' (w u).ne_zero]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, hR, hT, Finset.sum_mul, mul_assoc]

variable [Fintype I] [∀ i, Fact (¬ IsSquare (radicands r d i))]
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))

def sheetRows (y : Target r d S) (u : Row d W) : ℂ :=
  finiteRead σ y.2 u * ev y.1 (realPart r u)

def orbitalRows (x : Source I S) (u : Row d W) : ℂ :=
  finiteOrbital O σ x.2 u * regular μ dt (realLambda ∘ a) t (globalSamples r S d W) x.1 (index r u)

def OrbitalAgreement (l : Source I S →₀ ℂ) (q : Target r d S →₀ ℂ) : Prop :=
  Finsupp.linearCombination ℂ (orbitalRows r O σ a t μ dt) l =
    Finsupp.linearCombination ℂ (sheetRows r σ) q

omit [BorelSpace (SL(2, ℝ))] [∀ i, (μ i).IsHaarMeasure] in
theorem orbitalAgreement_iff (l : Source I S →₀ ℂ) (q : Target r d S →₀ ℂ) :
    OrbitalAgreement r O σ a t μ dt l q ↔ RegularAgreement r N a t μ dt W l q := by
  apply cancel_rows (sheetWeight σ)
  · intro x u
    rw [orbitalRows, finiteOrbital_eq, groupRows, mul_right_comm]
  · intro y u
    rw [sheetRows, finiteRead_eq, rows, mul_right_comm]

theorem orbitalAgreement_iff_value [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)
    (l : Source I S →₀ ℂ) (q : Target r d S →₀ ℂ) :
    OrbitalAgreement r O σ a t μ dt l q ↔
      ∀ (w : LocalRow d W) (z : Points (radicands r d)),
        value r (l.mapDomain (transferPair r N a t μ dt)) w.val z = value r q w.val z :=
  (orbitalAgreement_iff r O σ a t μ dt l q).trans
    (regularAgreement_iff_value r N a t μ dt hW l q)

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints Langlands.Stabilization.TwistedElliptic
open Centralizer GaloisH1 StableIndexCount OrbitalAverage

variable [DecidableEq I] [Fintype J] [Fintype H] [DecidableEq J]
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) (π : H → J)
  {L : QuasiSplitChart K} {G : GroupScheme (Spec (CommRingCat.of K))}
  {τ : G ≅ G} {D : TwistedInnerForm τ L} {B : EllipticEndoscopy L}
  {ha : EndoscopicAutomorphismStatement.{0}}
  {m : B.Measures D ha} {f : Test G} {g : B.FunctionSpace D}
  {P : positiveTwistedCentre τ → Source I S →₀ ℂ}
  {Q : positiveTwistedCentre τ → Target r d S →₀ ℂ}

theorem Conorms.matchesTranslates_orbital [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)
    (h : Conorms r hz A π N a t μ dt W m f g P Q)
    (he : ∀ l, ∃ (O' : Quotients N) (σ' : Sheets d W),
      OrbitalAgreement r O' σ' a t μ dt (P l) (Q l)) : MatchesTranslates m f g := by
  apply Conorms.matchesTranslates r hz A π N a t μ dt hW h
  intro l
  obtain ⟨O', σ', hl⟩ := he l
  exact (orbitalAgreement_iff r O' σ' a t μ dt _ _).mp hl

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
