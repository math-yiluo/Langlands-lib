import Langlands.Endoscopy.CoTempered.InitialMonodromy
import Langlands.Endoscopy.Parameter.TensorBlocks

/-! # Tensor block expansions in the initial case -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne

universe u v w

variable {W : Type w}

/-- The associated L-parameter after exchanging a tempered multiset, with
the weights written in descending order as in `arthurBlock`. -/
def initialStrings (φ : Multiset (W × ℕ)) : Multiset (W × ℤ × ℕ) :=
  φ.bind fun t => (Finset.univ : Finset (Fin t.2)).val.map fun i : Fin t.2 =>
    (t.1, (t.2 : ℤ) - 1 - 2 * (i : ℕ), 1)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)

/-- A single GL block with trivial Deligne factor after specialization of
its Arthur factor. The base Weil representation already includes conjugation. -/
def InitialGLShape {N h : ℕ} (φ : LRep nonarchimedean (weilSubgroup F E) N)
    (τ : LRep nonarchimedean (weilSubgroup F E) h) (n : ℕ) : Prop :=
  ∃ (e : (Σ _ : Fin n, Fin h × Fin ((1 : ℕ+) : ℕ)) ≃ Fin N) (g : ComplexGL N),
    ∀ t : weilSubgroup F E × SL₂, (g : Matrix (Fin N) (Fin N) ℂ) * (φ.val t).val =
      Matrix.reindex e e (blockFamily F E (fun _ : Fin n => τ)
        (fun i : Fin n => (n : ℤ) - 1 - 2 * (i : ℕ)) (fun _ => 1) t) *
        (g : Matrix (Fin N) (Fin N) ℂ)

/-- A presentation of the second L-parameter as a sum of twisted blocks,
with the class, doubled twist and Deligne length recorded in `Δ`. -/
def InitialFamilyShape {M : ℕ} {m : W → ℕ} (χ : LRep nonarchimedean (weilSubgroup F E) M)
    (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b)) (Δ : Multiset (W × ℤ × ℕ)) : Prop :=
  ∃ (r : ℕ) (b : Fin r → W) (c : Fin r → ℤ) (d : Fin r → ℕ+)
    (e : (Σ i, Fin (m (b i)) × Fin (d i)) ≃ Fin M) (g : ComplexGL M),
    Δ = Finset.univ.val.map (fun i => (b i, c i, (d i : ℕ))) ∧
    ∀ t : weilSubgroup F E × SL₂, (g : Matrix (Fin M) (Fin M) ℂ) * (χ.val t).val =
      Matrix.reindex e e (blockFamily F E (fun i => ρ (b i)) c d t) *
        (g : Matrix (Fin M) (Fin M) ℂ)

/-- Explicit monodromy factors for a tensor with a single specialized GL block. -/
def InitialTensorStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
    {N M h : ℕ} {W : Type w} {m : W → ℕ}
    (φ : LRep nonarchimedean (weilSubgroup F E) N) (χ : LRep nonarchimedean (weilSubgroup F E) M)
    (τ : LRep nonarchimedean (weilSubgroup F E) h)
    (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b)) (n : ℕ),
    (∀ x : SL₂, τ.val (1,x) = 1) → (∀ b (x : SL₂), (ρ b).val (1,x) = 1) →
    InitialGLShape F E φ τ n →
    let q := (residueCardinality F E : ℝ)
    let Z := fun b => weilSpectrum.{u,v} F E (tensorL τ (ρ b))
    (∀ Δ, InitialFamilyShape F E χ ρ Δ → ∀ s : ℂ,
      monodromyFactor.{u,v} F E (tensorL φ χ) s = initialDenominator q Z n Δ s) ∧
    (∀ ψ, InitialFamilyShape F E χ ρ (initialStrings ψ) → ∀ s : ℂ,
      monodromyFactor.{u,v} F E (tensorL φ χ) s = initialNumerator q Z n ψ s)

end Langlands.Endoscopy.CoTempered
