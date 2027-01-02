import Langlands.Stabilization.Descent.CoveringDecomposition
import Langlands.Stabilization.Descent.CoveringExponential
import Langlands.Representation.Tensor.ProductFunctionals

/-! # Realization of the covering tests and reuse of the exponential windows -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global GroupScheme Nonstandard Nonstandard.Local Endoscopy.Weighted Filter
open scoped Classical _root_.Topology Nonstandard.Local TensorProduct ContDiff

universe u

namespace CoveringDecomposition

variable {F : Type} [Field F] [NumberField F] {v : Place F} {V : Finset (Place F)}

/-- The local group tests with their vector space operations. -/
def factors (A : LocalPin v) : Submodule ℂ (rationalPoints A.group → ℂ) where
  carrier := {f | groupSmooth v A f ∧ HasCompactSupport f}
  zero_mem' := by
    refine ⟨?_, HasCompactSupport.zero⟩
    cases v with
    | inl _ => exact fun _ _ _ => contDiff_const
    | inr _ => exact IsLocallyConstant.const 0
  add_mem' := by
    intro f g hf hg
    refine ⟨?_, hf.2.add hg.2⟩
    cases v with
    | inl _ => exact fun n q hq => (hf.1 n q hq).add (hg.1 n q hq)
    | inr _ => exact IsLocallyConstant.comp₂ hf.1 hg.1 (· + ·)
  smul_mem' := by
    intro c f hf
    refine ⟨?_, hf.2.smul_left⟩
    cases v with
    | inl _ => exact fun n q hq => contDiff_const.smul (hf.1 n q hq)
    | inr _ => exact IsLocallyConstant.comp hf.1 (c • ·)

variable (P : Pins V)

abbrev GroupTensor := ⨂[ℂ] a, ↥(factors (P a))

def atPoint (a : V) (x : rationalPoints (P a).group) : Module.Dual ℂ ↥(factors (P a)) :=
  (LinearMap.proj x).comp (factors (P a)).subtype

/-- Pointwise realization of the algebraic tensor at the places in `V`. -/
def tensorEval : GroupTensor P →ₗ[ℂ] (GroupFamily P → ℂ) :=
  LinearMap.pi fun g => FiniteTensor.productFunctional (fun a => atPoint P a (g a))

variable {P} {B : Pinned F} {U : Ordinary.{u} B V}

/-- A raw product operation on local subspaces with the usual evaluation law.
The full local tests are allowed by taking every subspace to be top. -/
def Generated (C : Chart U P) : Prop :=
  ∃ (S : ∀ a, Submodule ℂ ↥(factors (P a)))
    (mul : MultilinearMap ℂ (fun a => ↥(S a)) U.input.ordinary.Test),
    Submodule.span ℂ (Set.range mul) = ⊤ ∧
    ∀ f g, C.realize (mul f) g = ∏ a, (f a).val.val (g a)

/-- The window contains an entire tube of small parameter values. -/
def Fits {A : LocalPin v} (p : NilParameter A) (W : CoveringExponential.Window A) : Prop :=
  regular v A W.exp ∧ ∀ᶠ c in 𝓝 (0 : ℝ), ∀ Y, p.val Y = c → Y ∈ W.domain

end CoveringDecomposition

open CoveringDecomposition

/-- Identify the tensor image and construct the algebraic hypothesis for the
same coordinates that carry the single-product comparison. -/
def CoveringWindowStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} (P : Pins V),
    Function.Injective (tensorEval P) ∧ LinearMap.range (tensorEval P) = products P) ∧
  (∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {B : Pinned F} {U : Ordinary.{u} B V} {P : Pins V} (C : Chart U P),
    (Generated C → LinearMap.range C.realize ≤ products P) ∧
    ∀ (a : V) (p : NilParameter (P a)) (W : CoveringExponential.Window (P a)),
      Fits p W → LocalExponential p) ∧
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {M : Presentations.{u}} {r : M.Row V} {G : Germs r.model.D}
    (m : CoveringExponential.Model r G), Generated r.model.C →
    (∀ a, Fits (G.p a) (m.atlas.window a)) → Algebraic m.coordinates

end Langlands.Stabilization.Descent
