import Langlands.Endoscopy.Classification.LatePrincipal
import Langlands.Stabilization.Global.HeckePositive

/-! # Supplementary comparison with local support depending on Hecke type -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical ComplexOrder
open Langlands.Stabilization.Global Langlands.Stabilization.Global.PositiveCharacters

namespace Langlands.Endoscopy.Classification
universe a b d l m n p r s

namespace Late.Supplement.System

/-- Fix the Hecke types before requesting the leading probes for a finite list
of local characters. Each probe kills the allowed terms with arbitrary away
coefficients. The spectral rows are those of the given compatible tests. -/
def LeadingTests (Y : System.{a,b,d,l,m}) : Prop :=
  ∀ (c : Y.Rep → ℝ), (∀ π, 0 ≤ c π) → ∀ π, ∃ K : Finset Y.HeckeType,
    ∀ U : Finset Y.Local, ∃ (V : Type) (R : OrbitBlock V (fun ρ f => Y.trace ρ (Y.test ρ f)) c),
      π ∈ R.indices ∧ ∀ i ∈ R.indices,
        (∀ b, Y.hecke ((R.probe i).test b) ∈ K) ∧
        ∀ τ ∈ U, τ ∉ Y.forbidden → ∀ g : Y.Away → ℂ,
          (R.probe i).eval (fun f => g (Y.away f) * Y.character τ f) = 0

/-- A decomposition of the composite spectrum into pairs, with the two
individual trace series, their multiplicities and the pure tensor traces. -/
structure Expansion.TensorSeries {Y : System.{a,b,d,l,m}} {U : Type n} {M : Type p}
    (D : Y.Expansion U M) (first : U → ℂ) (Λ : M → ℂ) where
  I : Type r
  J : Type s
  pair : I × J ≃ D.composite
  left : I → U → ℂ
  right : J → M → ℂ
  μ : I → ℝ
  ν : J → ℝ
  scale : D.b ≠ 0
  coeff : ∀ i j, (D.c (pair (i,j)).val : ℂ) = D.b * (μ i : ℂ) * (ν j : ℂ)
  trace : ∀ i j u z, Y.trace (pair (i,j)).val (D.tensor (pair (i,j)) u z) = left i u * right j z
  one : ∀ u, HasSum (fun i => (μ i : ℂ) * left i u) (first u)
  two : ∀ z, HasSum (fun j => (ν j : ℂ) * right j z) (Λ z)

end Late.Supplement.System

/-- Separation on compatible families and a criterion for the supplementary
summand, including vanishing of the product in the comparison. -/
def LateSupplementRowsStatement : Prop :=
  ∀ (Y : Late.Supplement.System.{a,b,d,l,m}),
    (Y.LeadingTests → Y.Separates) ∧
    ∀ {U : Type n} {M : Type p} (D : Y.Expansion U M) (first : U → ℂ) (Λ : M → ℂ),
      D.TensorSeries.{a,b,d,l,m,n,p,r,s} first Λ → D.Contains first Λ ∧
        (Y.LeadingTests → Y.Relation D.c D.δ → ∀ u z, first u * Λ z = 0)

end Langlands.Endoscopy.Classification
