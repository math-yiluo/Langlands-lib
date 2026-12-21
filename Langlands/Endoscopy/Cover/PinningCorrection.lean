import Langlands.Endoscopy.TransferFactor.ChiEmbedding

/-! # The sign correction on simple dual root homomorphisms

Kaletha, *Covers of reductive groups and functoriality*, Lemma 3.1.2
and the boundary relation before (3.1.3).
-/

noncomputable section

namespace Langlands.Endoscopy.Cover

open Multiplicative Parameter TransferFactor

universe u v w t

section

variable {I : Type v} {W : Type u} [Group W] {n : ℕ}

/-- The multiplier is indexed by the target simple root of `σ`. -/
def RootMultiplier (U : I → ℂ → ComplexGL n) (π : W →* Equiv.Perm I)
    (m : W → ComplexGL n) (ε : W → I → ℂˣ) : Prop :=
  ∀ σ i r, m σ * U ((π σ)⁻¹ i) r * (m σ)⁻¹ = U i ((ε σ i : ℂ) * r)

/-- Change each root parameter by a scalar. -/
def scaleRoots (U : I → ℂ → ComplexGL n) (d : I → ℂˣ) : I → ℂ → ComplexGL n :=
  fun i r => U i ((d i : ℂ) * r)

/-- The simple root values of a dual torus element, in the adjoint torus. -/
def simpleValues {ι : Type v} {X : Type w} {Y : Type t}
    [AddCommGroup X] [AddCommGroup Y] (P : RootPairing ι ℤ X Y) (b : P.Base)
    (a : Multiplicative Y →* ℂˣ) : b.support → ℂˣ :=
  fun i => a (ofAdd (P.coroot i))

end

/-- For a section preserving the simple root homomorphisms up to signs, the
simple root coordinates uniquely specify the correcting adjoint cochain.
It lifts to the dual torus. Its coboundary is the image of the factor set,
and changing the adapted pinning changes the cochain by a coboundary. -/
def PinningCorrectionStatement : Prop :=
  ∀ (W : Type u) [Group W] (n : ℕ) (grp : Subgroup (ComplexGL n × W))
    (ι : Type v) (X : Type w) (Y : Type t) [AddCommGroup X] [AddCommGroup Y]
    (P : RootPairing ι ℤ X Y) (b : P.Base)
    (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
    (u : ι → Multiplicative ℂ →* ComplexGL n)
    (π : W →* Equiv.Perm b.support) (m : W → ComplexGL n),
    let U := fun (i : b.support) (r : ℂ) => u i (ofAdd r)
    (∀ i ∈ b.support, IsDualRootHom grp j (P.coroot i) (u i)) →
    (∀ i ∈ b.support, Function.Injective (u i)) →
    (∀ σ i, ∃ e : ℂˣ, e ^ 2 = 1 ∧ ∀ r : ℂ,
      m σ * U ((π σ)⁻¹ i) r * (m σ)⁻¹ = U i ((e : ℂ) * r)) →
    ∃ ε : W → b.support → ℂˣ,
      (∀ σ i, ε σ i ^ 2 = 1) ∧ RootMultiplier U π m ε ∧
      (∀ ε', RootMultiplier U π m ε' → ε' = ε) ∧
      (∃ x : W → Multiplicative Y →* ℂˣ, ∀ σ, simpleValues P b (x σ) = ε σ) ∧
      (∀ x : W → Multiplicative Y →* ℂˣ,
        RootMultiplier U π (fun σ => (j (x σ))⁻¹ * m σ) 1 ↔
          ∀ σ, simpleValues P b (x σ) = ε σ) ∧
      (∀ σ τ z, m σ * m τ = j z * m (σ * τ) →
        ∀ i, simpleValues P b z i = ε σ i * ε τ ((π σ)⁻¹ i) * (ε (σ * τ) i)⁻¹) ∧
      ∀ d : b.support → ℂˣ, (∀ i, d i ^ 2 = 1) →
        ∃ ε', RootMultiplier (scaleRoots U d) π m ε' ∧
          (∀ σ i, ε' σ i ^ 2 = 1) ∧
          ∀ σ i, ε' σ i = d i * (d ((π σ)⁻¹ i))⁻¹ * ε σ i

end Langlands.Endoscopy.Cover
