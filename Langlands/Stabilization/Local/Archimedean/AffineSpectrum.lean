import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Elliptic spectral coefficients and Weyl averaging, IX.8.4 (3) -/

noncomputable section
open MeasureTheory
namespace Langlands.Stabilization.Local.Archimedean

universe f h w x d y t

/-- `H` indexes triples of an elliptic pair and one affine subspace.
`X i` is the measured affine subspace. `χ` evaluates the elliptic character
of the constant term. -/
structure AffineSpectrum (F : Type f) where
  H : Type h
  X : H → Type x
  [meas : ∀ i, MeasurableSpace (X i)]
  μ : ∀ i, Measure (X i)
  χ : F → ∀ i, X i → ℂ
  W : Type w
  [group : Group W]
  [finite : Fintype W]
  [action : MulAction W H]
  move : ∀ g : W, ∀ i : H, X i ≃ᵐ X (g • i)
  comp : ∀ (g k : W) i (ξ : X i),
    (⟨g • k • i, move g _ (move k i ξ)⟩ : Σ j, X j) = ⟨(g * k) • i, move (g * k) i ξ⟩
  preserve : ∀ g i, MeasurePreserving (move g i) (μ i) (μ (g • i))
  /-- Multiplier on character evaluations. For linear traces it is the inverse
  of the scalar relating the transported and chosen representatives. -/
  z : W → H → ℂˣ
  cocycle : ∀ g k i, z (g * k) i = z k i * z g (k • i)
  character : ∀ f g i ξ, χ f (g • i) (move g i ξ) = z g i * χ f i ξ

attribute [instance] AffineSpectrum.meas AffineSpectrum.group AffineSpectrum.finite
  AffineSpectrum.action

namespace AffineSpectrum
variable {F : Type f} (S : AffineSpectrum.{f,h,w,x} F)

/-- The discrete indices, their chosen decompositions (1), and the change
of variables from each affine space back to the discrete twist space. -/
structure Decomposition where
  D : Type d
  Y : D → Type y
  [meas : ∀ b, MeasurableSpace (Y b)]
  ν : ∀ b, Measure (Y b)
  χ : F → ∀ b, Y b → ℂ
  plane : D → S.H
  [finite : ∀ i, Finite (plane ⁻¹' {i})]
  coord : ∀ i (b : plane ⁻¹' {i}), S.X i ≃ᵐ Y b.val
  preserve : ∀ i b, MeasurePreserving (coord i b) (S.μ i) (ν b.val)
  c : D → ℂ
  character : ∀ f i b ξ, χ f b.val (coord i b ξ) = c b.val * S.χ f i ξ

attribute [instance] Decomposition.meas Decomposition.finite

abbrev Coeff := ∀ i, S.X i → ℂ

def Symmetric (φ : S.Coeff) : Prop := ∀ (g : S.W) i ξ,
  φ i ξ = S.z g i * φ (g • i) (S.move g i ξ)

def average (φ : S.Coeff) : S.Coeff := fun i ξ =>
  (Fintype.card S.W : ℂ)⁻¹ * ∑ g : S.W, (S.z g i : ℂ) * φ (g • i) (S.move g i ξ)

namespace Decomposition
variable {S} (B : S.Decomposition.{f,h,w,x,d,y})

abbrev Coeff := ∀ b, B.Y b → ℂ

def pull (φ : B.Coeff) (i : S.H) (b : B.plane ⁻¹' {i}) (ξ : S.X i) : ℂ :=
  B.c b.val * φ b.val (B.coord i b ξ)

def collect (φ : B.Coeff) : S.Coeff := fun i ξ =>
  ∑' b : B.plane ⁻¹' {i}, B.pull φ i b ξ

def convert (φ : B.Coeff) : S.Coeff := S.average (B.collect φ)

end Decomposition
end AffineSpectrum

/-- Transport of a convergent discrete expansion to a symmetric elliptic
expansion. A family of submodules permits simultaneous regularity conditions
on coefficients depending on an auxiliary test function. -/
def AffineSpectrumStatement : Prop :=
  ∀ {F : Type f} (S : AffineSpectrum.{f,h,w,x} F) (B : S.Decomposition.{f,h,w,x,d,y})
    {T : Type t} (φ : T → B.Coeff) (J : T → F → ℂ)
    (C : ∀ i, Submodule ℂ (T → S.X i → ℂ)),
    (∀ g i (u : T → S.X (g • i) → ℂ), u ∈ C (g • i) →
      (fun a x => u a (S.move g i x)) ∈ C i) →
    (∀ i b, (fun a => B.pull (φ a) i b) ∈ C i) →
    (∀ a f b, Integrable (fun y => φ a b y * B.χ f b y) (B.ν b)) →
    (∀ a f, HasSum (fun b => ∫ y, φ a b y * B.χ f b y ∂B.ν b) (J a f)) →
    (∀ i, (fun a => B.convert (φ a) i) ∈ C i) ∧
    (∀ a, S.Symmetric (B.convert (φ a))) ∧
    (∀ a f i, Integrable (fun x => B.convert (φ a) i x * S.χ f i x) (S.μ i)) ∧
    (∀ a f, HasSum (fun i => ∫ x, B.convert (φ a) i x * S.χ f i x ∂S.μ i) (J a f))

end Langlands.Stabilization.Local.Archimedean
