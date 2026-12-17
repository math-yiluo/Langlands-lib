import Langlands.Endoscopy.ECR.FiniteDerivative
import Langlands.Endoscopy.ECR.GradedDerivative

/-! # The iterated twisted derivative on finite characters of general linear groups -/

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
    [∀ n, MeasurableSpace (GeneralLinear n E.Carrier)]
    [∀ n, BorelSpace (GeneralLinear n E.Carrier)]
    (μ : ∀ n, Measure (GeneralLinear n E.Carrier)) [∀ n, (μ n).IsHaarMeasure]

/-- Finite twisted characters of rank `n` with the Haar measures fixed by rank. -/
abbrev Characters (n : ℕ) := ↥(traceSpan.{v,w} (glTwist σ n hσ) (μ n))

/-- Inclusion in the direct sum, retaining the rank of the input. -/
def inclusion (n : ℕ) : Characters.{u,v,w} σ hσ μ n →ₗ[ℂ] ⨁ i, Characters.{u,v,w} σ hσ μ i :=
  lof ℂ ℕ (Characters.{u,v,w} σ hσ μ) n

omit [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier] in
theorem inclusion_injective (n : ℕ) : Function.Injective (inclusion.{u,v,w} σ hσ μ n) :=
  DirectSum.of_injective (β := Characters.{u,v,w} σ hσ μ) n

variable [∀ m, MeasurableSpace (Product d m E.Carrier)]
    [∀ m, BorelSpace (Product d m E.Carrier)]

/-- The twisted derivative for a fixed outside test across all ranks. -/
def step (m : ℕ) : Characters.{u,v,w} σ hσ μ (d+m+d) →ₗ[ℂ] Characters.{u,v,w} σ hσ μ m :=
  finiteDerivative.{u,v,w,r} σ hσ hc τ ha hi Measure.haar (μ m) hd (μ (d+m+d))

/-- Symmetric twisted derivative on the direct sum of finite twisted character spaces. -/
def totalDerivative : Module.End ℂ (⨁ i, Characters.{u,v,w} σ hσ μ i) :=
  operator (V := Characters.{u,v,w} σ hσ μ) (d := d) (step.{u,v,w,r} σ hσ hc τ ha hi hd μ)

/-- Order `k` divided derivative, read in rank `m` on a source of rank `n`. -/
def higherDerivative (k m n : ℕ) : Characters.{u,v,w} σ hσ μ n →ₗ[ℂ] Characters.{u,v,w} σ hσ μ m :=
  toRank (V := Characters.{u,v,w} σ hσ μ) (d := d) (step.{u,v,w,r} σ hσ hc τ ha hi hd μ) k m n

theorem totalDerivative_inclusion (x : Characters.{u,v,w} σ hσ μ (d+m+d)) :
    totalDerivative.{u,v,w,r} σ hσ hc τ ha hi hd μ (inclusion σ hσ μ (d+m+d) x) =
      inclusion σ hσ μ m (step.{u,v,w,r} σ hσ hc τ ha hi hd μ m x) :=
  operator_lof (V := Characters.{u,v,w} σ hσ μ) (d := d) (step.{u,v,w,r} σ hσ hc τ ha hi hd μ) m x

theorem totalDerivative_low {n : ℕ} (h : n < 2*d) (x : Characters.{u,v,w} σ hσ μ n) :
    totalDerivative.{u,v,w,r} σ hσ hc τ ha hi hd μ (inclusion σ hσ μ n x) = 0 :=
  operator_low (V := Characters.{u,v,w} σ hσ μ) (d := d) (step.{u,v,w,r} σ hσ hc τ ha hi hd μ) h x

theorem higherDerivative_inclusion (k m n : ℕ) (h : n = m + 2*d*k) (x : Characters.{u,v,w} σ hσ μ n) :
    inclusion σ hσ μ m (higherDerivative.{u,v,w,r} σ hσ hc τ ha hi hd μ k m n x) =
      divided (totalDerivative.{u,v,w,r} σ hσ hc τ ha hi hd μ) k (inclusion σ hσ μ n x) :=
  lof_toRank (V := Characters.{u,v,w} σ hσ μ) (d := d) (step.{u,v,w,r} σ hσ hc τ ha hi hd μ) k m h x

theorem higherDerivative_zero (k m n : ℕ) (h : n ≠ m + 2*d*k) :
    higherDerivative.{u,v,w,r} σ hσ hc τ ha hi hd μ k m n = 0 :=
  toRank_zero (V := Characters.{u,v,w} σ hσ μ) (d := d) (step.{u,v,w,r} σ hσ hc τ ha hi hd μ) k m n h

theorem totalDerivative_eventually_zero (x : ⨁ i, Characters.{u,v,w} σ hσ μ i) :
    ∃ b : ℕ, ∀ k > b, divided (totalDerivative.{u,v,w,r} σ hσ hc τ ha hi hd μ) k x = 0 :=
  eventually_zero (V := Characters.{u,v,w} σ hσ μ) (d := d) (step.{u,v,w,r} σ hσ hc τ ha hi hd μ) hd x

variable {A : SmoothRep.{0,v,w} ℂ (GeneralLinear (d+m+d) E.Carrier)}
    (T : TwistedExtension (glTwist σ (d+m+d) hσ) A.representation) (hf : A.HasFiniteLength)
    (ν : Measure (Product d m E.Carrier)) [ν.IsHaarMeasure]

theorem step_character :
    (step.{u,v,w,r} σ hσ hc τ ha hi hd μ m
      (finiteCharacter σ hσ (μ (d+m+d)) T hf)).val =
      derivative σ hσ hc τ ha hi ν (μ m) hd A T hf := by
  rw [step,finiteDerivative_independent σ hσ hc τ ha hi _ _ _ _ ν,
    finiteDerivative_character]

theorem higherDerivative_one :
    (higherDerivative.{u,v,w,r} σ hσ hc τ ha hi hd μ 1 m (d+m+d)
      (finiteCharacter σ hσ (μ (d+m+d)) T hf)).val =
      derivative σ hσ hc τ ha hi ν (μ m) hd A T hf := by
  have he :
      higherDerivative.{u,v,w,r} σ hσ hc τ ha hi hd μ 1 m (d+m+d) =
        step.{u,v,w,r} σ hσ hc τ ha hi hd μ m := by
    apply LinearMap.ext
    intro x
    apply inclusion_injective σ hσ μ m
    rw [higherDerivative_inclusion σ hσ hc τ ha hi hd μ 1 m (d+m+d) (by omega),divided_one,
      totalDerivative_inclusion]
  rw [he,step_character σ hσ hc τ ha hi hd μ T hf ν]

end Langlands.Endoscopy.ECR.SymmetricBlocks
