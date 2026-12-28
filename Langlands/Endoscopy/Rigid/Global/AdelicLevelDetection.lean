import Langlands.Endoscopy.Rigid.Global.AdelicLevel
import Langlands.Endoscopy.Rigid.Global.ResolutionEvaluation

/-! # Local detection for degree two of a finite adelic resolution

The injectivity part of Kottwitz–Shelstad, *Foundations of twisted
endoscopy*, Lemma C.1.B for the rigid two-term complex at one index.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.AdelicLevel

open Galois Resolution

universe u

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i : Index F} (v : Place F)

local notation "D" => Gal(AlgebraicClosure (Completion v)/Completion v)
local notation "L" => AlgebraicClosure (Completion v)

/-- Restrict the degree-two cochain to the decomposition group, then evaluate. -/
def Cocycle.localA (c : Cocycle ι i) (σ τ : D) : TPoints ι i L :=
  Points.specialize ι v (c.a (decomp ι v σ, decomp ι v τ))

/-- Restrict and evaluate the degree-one cochain in the second torus. -/
def Cocycle.localB (c : Cocycle ι i) (σ : D) : UPoints ι i L :=
  Points.specialize ι v (c.b (decomp ι v σ))

/-- A change between the specialized total cocycles over the completion. -/
structure LocalChange (c d : Cocycle ι i) where
  t : D → TPoints ι i L
  u : UPoints ι i L
  continuous_t : Continuous t
  first : ∀ σ τ, c.localA v σ τ * t (σ * τ) = t σ * (σ • t τ) * d.localA v σ τ
  second : ∀ σ, c.localB v σ * (σ • u) = isogeny ι i L (t σ) * u * d.localB v σ

/-- Specialization respects adelic changes. -/
def Change.localize {c d : Cocycle ι i} (w : Change c d) : LocalChange v c d where
  t σ := Points.specialize ι v (w.t (decomp ι v σ))
  u := Points.specialize ι v w.u
  continuous_t := continuous_of_discreteTopology.comp (w.continuous_t.comp (decomp ι v).continuous)
  first σ τ := by
    simpa only [Cocycle.localA, map_mul, specialize_T_smul] using
      congrArg (Points.specialize ι v) (w.first (decomp ι v σ) (decomp ι v τ))
  second σ := by
    have h := congrArg (Points.specialize ι v) (w.second (decomp ι v σ))
    rw [map_mul, map_mul, map_mul, specialize_U_smul] at h
    exact h

/-- In degree two, equality at all completions detects equality in the
adelic hypercohomology of the finite-index resolution. -/
def DetectionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (i : Index F) (c d : Cocycle ι i), (∀ v : Place F, Nonempty (LocalChange v c d)) →
      c.toClass = d.toClass

end Langlands.Endoscopy.Rigid.Global.AdelicLevel
