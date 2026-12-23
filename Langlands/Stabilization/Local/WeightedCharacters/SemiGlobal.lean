import Langlands.Stabilization.Local.WeightedCharacters.LeviTriangle
import Langlands.Stabilization.Local.CompactTheta
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Semi-global invariant weighted characters and splitting over places -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer MeasureTheory Classical Finset GMFamily
open scoped TensorProduct

universe u v w x r t b

/-- Relative split components above the product of the local bottom Levis.
`U` is the complement of the diagonal global bottom split component.
`lift l` is the least global Levi containing the local tuple `l`. -/
structure PlaceSpaces (Γ : Type w) [PartialOrder Γ] (K : Type x) [PartialOrder K]
    (E : Type r) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  U : Submodule ℝ E
  V : K → Submodule ℝ E
  G : Γ → Submodule ℝ E
  lift : K → Γ
  mono : Monotone V
  ordered : Monotone lift
  span : ∀ l, G (lift l) = U ⊔ V l

variable {Γ : Type w} [PartialOrder Γ] {E : Type r} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace PlaceSpaces

variable {K : Type x} [PartialOrder K] (P : PlaceSpaces Γ K E)

def d (g : Γ) (l : K) : ℝ :=
  if P.lift l = g then measureFactor P.U (P.V l) (P.G g) else 0

/-- The second splitting coefficient after fixing the local tuple `k`. -/
def above (k : K) (g : Γ) (l : K) : ℝ :=
  if k ≤ l ∧ P.lift l = g then measureFactor
    ((P.V k)ᗮ ⊓ P.G (P.lift k)) ((P.V k)ᗮ ⊓ P.V l) ((P.V k)ᗮ ⊓ P.G g) else 0

end PlaceSpaces

namespace SemiGlobal

variable {ι : Type t} [Fintype ι] {Λ : ι → Type x} [∀ v, PartialOrder (Λ v)]
    {A : Γ → Tests.{u,v}} {B : ∀ v, Λ v → Tests.{u,v}}

/-- Height tuples whose projected sum is the prescribed global height. -/
def fibre {Z : Type*} [AddCommGroup Z] {Y : ι → Type*} (p : ∀ v, Y v → Z) (X : Z) :
    Set (∀ v, Y v) := {y | ∑ v, p v (y v) = X}

/-- Product of linear evaluations on a tensor of local tests or classes. -/
def evaluate {M : ι → Type u} [∀ v, AddCommGroup (M v)] [∀ v, Module ℂ (M v)]
    (F : ∀ v, M v →ₗ[ℂ] ℂ) : (⨂[ℂ] v, M v) →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ ι ℂ).compLinearMap F)

/-- Constant terms of a global test in a tuple of local Levis. -/
structure Terms (A : Γ → Tests.{u,v}) (B : ∀ v, Λ v → Tests.{u,v}) where
  test : ∀ g (l : ∀ v, Λ v), (A g).Test →ₗ[ℂ] (⨂[ℂ] v, (B v (l v)).Test)
  orbital : ∀ g (l : ∀ v, Λ v), (A g).Q →ₗ[ℂ] (⨂[ℂ] v, (B v (l v)).Q)

variable [∀ v, Fintype (Λ v)] (P : PlaceSpaces Γ (∀ v, Λ v) E)
  (D : Terms A B) (C : CompactSystem A) (L : ∀ v, CompactSystem (B v))

/-- Constant terms of the semi-global Levi maps, only at the contributing
intermediate global Levi and on tuples of nonzero weight. -/
def Splitting : Prop :=
  ∀ g k, P.lift k ≤ g → P.d (P.lift k) k ≠ 0 → ∀ f,
    D.orbital (P.lift k) k (C.cφ (P.lift k) g f) = ∑ l, (P.above k g l : ℂ) •
      PiTensorProduct.map (fun v => (L v).cφ (k v) (l v)) (D.test g l f)

def onTests (J : ∀ v l, (B v l).Test →ₗ[ℂ] ℂ) (g : Γ) : (A g).Test →ₗ[ℂ] ℂ :=
  ∑ l : ∀ v, Λ v, (P.d g l : ℂ) • (evaluate (fun v => J v (l v))).comp (D.test g l)

def onClasses (I : ∀ v, CompactSystem.Row (B v) ℂ) : CompactSystem.Row A ℂ :=
  fun g => ∑ l : ∀ v, Λ v, (P.d g l : ℂ) • (evaluate (fun v => I v (l v))).comp (D.orbital g l)

end SemiGlobal

open SemiGlobal

/-- MW X.4.6, pp. 1197–1198. Invariantization of the semi-global splitting
formula, including the single-place change of height and split component. -/
def SemiGlobalStatement : Prop :=
  ∀ {Γ : Type w} [PartialOrder Γ] [Fintype Γ] {E : Type r} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type t} [Fintype ι]
    {Λ : ι → Type x} [∀ v, PartialOrder (Λ v)] [∀ v, Fintype (Λ v)]
    {A : Γ → Tests.{u,v}} {B : ∀ v, Λ v → Tests.{u,v}}
    (P : PlaceSpaces Γ (∀ v, Λ v) E) (D : Terms A B) (C : CompactSystem A)
    (L : ∀ v, CompactSystem (B v)), Splitting P D C L →
    (∀ g k l, P.d (P.lift k) k * P.above k g l = if k ≤ l then P.d g l else 0) ∧
    (∀ (J : ∀ v l, (B v l).Test →ₗ[ℂ] ℂ) (I : ∀ v, CompactSystem.Row (B v) ℂ),
      (∀ v, (L v).Recursion (J v) (I v)) → C.Recursion (onTests P D J) (onClasses P D I)) ∧
    ∀ {Y : Type b} [MeasurableSpace Y] (μ : Measure Y)
      (J : Y → ∀ v l, (B v l).Test →ₗ[ℂ] ℂ) (I : Y → ∀ v, CompactSystem.Row (B v) ℂ)
      (J₀ : ∀ g, (A g).Test →ₗ[ℂ] ℂ) (I₀ : CompactSystem.Row A ℂ),
      (∀ y v, (L v).Recursion (J y v) (I y v)) → C.Recursion J₀ I₀ →
      (∀ g l, P.d g l ≠ 0 → (∀ f, Integrable (fun y =>
        evaluate (fun v => J y v (l v)) (D.test g l f)) μ) ∧
        (∀ q, Integrable (fun y => evaluate (fun v => I y v (l v)) (D.orbital g l q)) μ)) →
      (∀ g f, J₀ g f = ∑ l, (P.d g l : ℂ) * ∫ y,
        evaluate (fun v => J y v (l v)) (D.test g l f) ∂μ) →
      ∀ g q, (I₀ g q = ∑ l, (P.d g l : ℂ) * ∫ y,
        evaluate (fun v => I y v (l v)) (D.orbital g l q) ∂μ) ∧
        ∀ f : ∀ (l : ∀ v, Λ v) v, (B v (l v)).Q,
          (∀ l, P.d g l ≠ 0 → D.orbital g l q = PiTensorProduct.tprod ℂ (f l)) →
          I₀ g q = ∑ l, (P.d g l : ℂ) * ∫ y, ∏ v, I y v (l v) (f l v) ∂μ

end Langlands.Stabilization.Local.WeightedCharacters
