import Langlands.Endoscopy.ECR.IntegralPowers
import Langlands.Endoscopy.ECR.TwistedPowers
import Langlands.Endoscopy.ECR.DerivativeBound

/-! # Ordinary powers and rational coefficients of twisted derivatives -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear MeasureTheory BaseChange HarmonicAnalysis TwistedExtension
open Packet GradedDerivative DirectSum
universe u v w r

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {d m : ℕ} {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible)
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    (hd : 0 < d)

open OrdinarySelection SmoothRep.FiniteLengthGrothendieckGroup
abbrev Classes (E : PadicField.{v} p) [TopologicalSpace E.Carrier] (n : ℕ) := SmoothRep.FiniteLengthGrothendieckGroup.{0,v,w} ℂ
  (GeneralLinear n E.Carrier)

/-- Iterate the ordinary symmetric derivative with integral coefficients. -/
def ordinaryPower (k m n : ℕ) : (Classes.{v,w} E) n →ₗ[ℤ] (Classes.{v,w} E) m :=
  GradedDerivative.power (V := Classes.{v,w} E) (d := d) (ordinaryDerivative (E := E) σ τ hd) k m n

@[simp] theorem ordinaryPower_self (m : ℕ) :
    ordinaryPower.{u,v,w,r} (E := E) σ τ hd 0 m m = LinearMap.id :=
  power_self (V := Classes.{v,w} E) (d := d) (ordinaryDerivative (E := E) σ τ hd) m

theorem ordinaryPower_succ (k m j : ℕ) :
    ordinaryPower.{u,v,w,r} (E := E) σ τ hd (k+1) m (d+j+d) =
      (ordinaryPower (E := E) σ τ hd k m j).comp (ordinaryDerivative (E := E) σ τ hd j) :=
  power_succ (V := Classes.{v,w} E) (d := d) (ordinaryDerivative (E := E) σ τ hd) k m j

variable [∀ n, MeasurableSpace (GeneralLinear n E.Carrier)]
    [∀ n, BorelSpace (GeneralLinear n E.Carrier)]
    (μ : ∀ n, Measure (GeneralLinear n E.Carrier)) [∀ n, (μ n).IsHaarMeasure]
    [∀ m, MeasurableSpace (Product d m E.Carrier)] [∀ m, BorelSpace (Product d m E.Carrier)]
    (k m n : ℕ) {c : (Classes.{v,w} E) n} {x : Characters.{u,v,w} σ hσ μ n}

local notation "Δ" => ordinaryPower (E := E) σ τ hd k m n c
local notation "D" => higherDerivative σ hσ hc τ ha hi hd μ k m n x
local notation "M" => GeneralLinear m E.Carrier

/-- Clearing the factorial denominator gives the ordinary bound in every rank. -/
theorem higherDerivative_bound (h : TraceBound (glTwist σ n hσ) (μ n) c x.val) :
    TraceBound (glTwist σ m hσ) (μ m) Δ ((k.factorial : ℂ) • (D).val) := by
  refine power_relation (V := Classes.{v,w} E) (W := Characters.{u,v,w} σ hσ μ) (d := d)
    (ordinaryDerivative (E := E) σ τ hd) (step.{u,v,w,r} σ hσ hc τ ha hi hd μ)
    (fun i a y => TraceBound (glTwist σ i hσ) (μ i) a y.val) (fun _ => .zero) ?_ k m n h
  intro j a y hy
  exact characterDerivative_bound.{u,v,w,r} (m := j) σ hσ hc τ ha hi Measure.haar
    (μ j) hd (μ (d+j+d)) hy

theorem higherDerivative_of_length_zero (h : TraceBound (glTwist σ n hσ) (μ n) c x.val)
    (hz : (total M).onK0 Δ = 0) : D = 0 := by
  have he := (higherDerivative_bound σ hσ hc τ ha hi hd μ k m n (x := x) h).zero_of_length hz
  exact Subtype.ext ((smul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))

/-- If every ordinary occurrence is of a given type, the divided twisted derivative
is a rational multiple of its character, with a bounded numerator over `k!`. -/
theorem higherDerivative_scalar (h : TraceBound (glTwist σ n hσ) (μ n) c x.val)
    (Y : Simple.{v,w} M) (T : TwistedExtension (glTwist σ m hσ) Y.obj.representation)
    (hy : (specific Y.obj.representation).onK0 Δ = (total M).onK0 Δ) :
    ∃ z : ℤ, |z| ≤ (total M).onK0 Δ ∧ D = (((z : ℚ) / k.factorial : ℚ) : ℂ) •
      finiteCharacter σ hσ (μ m) (B := Y.obj) T (SmoothRep.hasFiniteLength_of_isIrreducible Y.property.1) := by
  obtain ⟨z,hz,he⟩ := (higherDerivative_bound σ hσ hc τ ha hi hd μ k m n (x := x) h).scalar Y T hy
  refine ⟨z,hz,Subtype.ext ?_⟩
  change (D).val = (((z : ℚ) / k.factorial : ℚ) : ℂ) •
    twistedDistribution (μ m) Y.obj.representation Y.property.2 T.op.toLinearMap
  have hn : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,div_eq_inv_mul,← smul_smul,← he,
    inv_smul_smul₀ hn]

end Langlands.Endoscopy.ECR.SymmetricBlocks
