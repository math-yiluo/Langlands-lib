import Langlands.Endoscopy.ECR.SelectedExtension

/-! # Detecting the involution on a simple derivative by its twisted character -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open MeasureTheory BaseChange HarmonicAnalysis
universe a b c u v w r

namespace TwistedExtension
variable {G : Type a} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {θ : MulAut G} (hc : Continuous θ)
    (hθ : Function.Involutive θ) {V : Type b} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (T : TwistedExtension θ ρ) (ha : IsAdmissible ρ)
    (hi : ρ.IsIrreducible) (μ : Measure G) [μ.IsHaarMeasure]

include hc hθ hi in
theorem trace_ne_zero : twistedDistribution μ ρ ha T.op.toLinearMap ≠ 0 := by
  have h := twistedDistribution_linearIndependent_of_iterate μ θ hc 2 (by decide) hθ
    (fun _ : Unit => ρ) (fun _ => ha) (fun _ => hi)
    (fun i j h => (h (Subsingleton.elim i j)).elim)
    (fun _ => T.op.toLinearMap) (fun _ g => LinearMap.ext (T.intertwine g))
    (fun _ => T.op.injective)
  exact h.ne_zero ()

include hc hθ hi in
/-- Equality up to a scalar at one Haar measure detects that same scalar on the operators. -/
theorem trace_scale_iff {W : Type c} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ G W} (D : TwistedExtension θ π) (hb : IsAdmissible π)
    (e : ρ.Equiv π) (z : ℂ) :
    twistedDistribution μ ρ ha T.op.toLinearMap = z • twistedDistribution μ π hb D.op.toLinearMap ↔
      ∀ v, e (T.op v) = z • D.op (e v) := by
  refine ⟨fun h => ?_, T.trace_scale D e μ ha hb⟩
  have hj := CyclicExtraction.irreducible_of_equiv e hi
  obtain ⟨t,_,ht⟩ := T.op_scale D e hb hj
  have he : t = z := smul_left_injective ℂ (D.trace_ne_zero hc hθ hb hj μ)
    ((T.trace_scale D e μ ha hb ht).symm.trans h)
  exact he ▸ ht

include hc hθ hi in
theorem eq_of_trace (D : TwistedExtension θ ρ)
    (h : twistedDistribution μ ρ ha T.op.toLinearMap = twistedDistribution μ ρ ha D.op.toLinearMap) :
    T = D := by
  have hu := (T.trace_scale_iff hc hθ ha hi μ D ha (Representation.Equiv.refl ρ) 1).mp
    (h.trans (one_smul ℂ _).symm)
  have he : T.op = D.op := LinearEquiv.ext fun v => (hu v).trans (one_smul ℂ _)
  cases T
  cases D
  congr

end TwistedExtension

namespace SymmetricBlocks
open GeneralLinear OrdinarySelection OccurrenceTest MixedProductTensor TwistedExtension
open SmoothRep.FiniteLengthGrothendieckGroup
open scoped Classical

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
    (hd : 0 < d) (A : SmoothRep.{0,v,w} ℂ (GeneralLinear (d+m+d) E.Carrier))
    (T : TwistedExtension (glTwist σ (d+m+d) hσ) A.representation) (hf : A.HasFiniteLength)
    [MeasurableSpace (Product d m E.Carrier)] [BorelSpace (Product d m E.Carrier)]
    [MeasurableSpace (GeneralLinear m E.Carrier)] [BorelSpace (GeneralLinear m E.Carrier)]

variable (Y : Simple.{v,w} (GeneralLinear m E.Carrier))
    (h : ordinaryDerivative (E := E) σ τ hd m (ofRepresentation A hf) = simpleClass Y)

/-- The unique extension on a given model of the simple ordinary derivative. -/
def derivativeExtension : TwistedExtension (glTwist σ m hσ) Y.obj.representation :=
  (exists_extension_of_ordinary_simple σ hσ hc τ ha hi hd A T hf Y h).choose

local notation "V" => derivativeExtension σ hσ hc τ ha hi hd A T hf Y h
variable (ν : Measure (Product d m E.Carrier)) [ν.IsHaarMeasure] (μ : Measure (GeneralLinear m E.Carrier))
local notation "δ" => derivative σ hσ hc τ ha hi ν μ hd A T hf

theorem derivativeExtension_trace [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] :
    δ = twistedDistribution μ Y.obj.representation Y.property.2 (V).op.toLinearMap :=
  (exists_extension_of_ordinary_simple σ hσ hc τ ha hi hd A T hf Y h).choose_spec ν μ

variable [μ.IsHaarMeasure]

include h in
theorem derivative_ne_zero_of_ordinary_simple : δ ≠ 0 := by
  rw [derivativeExtension_trace σ hσ hc τ ha hi hd A T hf Y h]
  exact (V).trace_ne_zero (continuous_glTwist σ m hσ hc) (glTwist_glTwist σ m hσ)
    Y.property.2 Y.property.1 μ

theorem derivative_eq_iff (D : TwistedExtension (glTwist σ m hσ) Y.obj.representation) :
    δ = twistedDistribution μ Y.obj.representation Y.property.2 D.op.toLinearMap ↔ V = D := by
  rw [derivativeExtension_trace σ hσ hc τ ha hi hd A T hf Y h]
  exact ⟨(V).eq_of_trace (continuous_glTwist σ m hσ hc) (glTwist_glTwist σ m hσ)
    Y.property.2 Y.property.1 μ D, fun e => by rw [e]⟩

/-- A zero-or-one coefficient in a comparison with another extension forces exact equality
of the two involutions. -/
theorem derivativeExtension_of_binary (D : TwistedExtension (glTwist σ m hσ) Y.obj.representation)
    {ε : ℂ} (hε : ε = 0 ∨ ε = 1)
    (he : δ = ε • twistedDistribution μ Y.obj.representation Y.property.2 D.op.toLinearMap) :
    ε = 1 ∧ V = D := by
  rcases hε with rfl | rfl
  · rw [zero_smul] at he
    exact (derivative_ne_zero_of_ordinary_simple σ hσ hc τ ha hi hd A T hf Y h ν μ he).elim
  · rw [one_smul] at he
    exact ⟨rfl,(derivative_eq_iff σ hσ hc τ ha hi hd A T hf Y h ν μ D).mp he⟩

end SymmetricBlocks
end Langlands.Endoscopy.ECR
