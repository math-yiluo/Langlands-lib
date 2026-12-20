import Langlands.Endoscopy.Tempered.SignedCyclesStatement
import Langlands.Endoscopy.Tempered.GLCycleWhittakerStatement

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory

universe i g a

/-- Signed permutation on blocks whose types depend on the block widths. -/
def permuteBlocks {I : Type i} (d : I → ℕ) (σ : Equiv.Perm I)
    (size : ∀ k, d (σ k) = d k) (ε : I → ZMod 2)
    {H : ℕ → Type g} (θ : ∀ n, H n → H n) (x : ∀ k, H (d k)) : ∀ k, H (d k) :=
  fun k => flipBy (θ (d k)) (ε k) (cast (congrArg H (size k)) (x (σ k)))

/-- Regroup the signed product into cyclic products with one possible
twist each, preserving product Haar measures and the subgroup characters
on the individual cycle axes. -/
def BlockRegroupingStatement : Prop :=
  ∀ {I : Type i} [Fintype I] (d : I → ℕ) (σ : Equiv.Perm I)
    (size : ∀ k, d (σ k) = d k) (ε : I → ZMod 2),
    ∃ (C : CycleCoordinates I) (n : Fin C.n → ℕ)
      (hd : ∀ j k, d (C.pos ⟨j,k⟩) = n j) (l : ℕ), 0 < l ∧
      (∀ j, C.change j 0 = 0 ∧ C.sign j = ∑ k, ε (C.pos ⟨j,k⟩)) ∧
      (∀ j k, σ (C.pos ⟨j,k⟩) = C.pos ⟨j,finRotate (C.m j + 1) k⟩) ∧
      (∑ k, ε k * (d k : ZMod 2)) = ∑ j, C.sign j * (n j : ZMod 2) ∧
      (∀ {A : Type a} (D : A → A), Function.Involutive D →
        ∀ b : I → A, signedAction D σ ε b = b →
          ∀ j, (∀ k, C.read D b j k = b (C.pos ⟨j,0⟩)) ∧
            (C.sign j ≠ 0 → D (b (C.pos ⟨j,0⟩)) = b (C.pos ⟨j,0⟩))) ∧
      ∀ {H : ℕ → Type g} [∀ r, Group (H r)] [∀ r, TopologicalSpace (H r)]
        [∀ r, IsTopologicalGroup (H r)] [∀ r, T2Space (H r)]
        [∀ r, LocallyCompactSpace (H r)] [∀ r, SecondCountableTopology (H r)]
        [∀ r, MeasurableSpace (H r)] [∀ r, BorelSpace (H r)]
        (θ : ∀ r, H r ≃ₜ* H r), (∀ r, Function.Involutive (θ r)) →
        let T := permuteBlocks d σ size ε (H := H) (fun r => θ r)
        (∀ x, T^[l] x = x) ∧
        ∃ α : (∀ k, H (d k)) ≃ₜ* (∀ j, Fin (C.m j + 1) → H (n j)),
          (∀ x j k, α x j k = flipBy (θ (n j)) (C.change j k)
            (cast (congrArg H (hd j k)) (x (C.pos ⟨j,k⟩)))) ∧
          (∀ x j k, α (T x) j k = if k = Fin.last (C.m j) then
            flipBy (θ (n j)) (C.sign j) (α x j 0)
            else α x j (finRotate (C.m j + 1) k)) ∧
          (∀ (μ : ∀ r, Measure (H r)) [∀ r, (μ r).IsHaarMeasure],
            (Measure.pi fun k => μ (d k)).map α =
              Measure.pi fun j => Measure.pi fun _ : Fin (C.m j + 1) => μ (n j)) ∧
          ∀ (N : ∀ r, Subgroup (H r)) (χ : ∀ r, N r →* ℂˣ),
            (∀ r, PreservesCharacter (θ r).toMonoidHom (N r) (χ r)) →
            ∀ j, ∃ axis : cycleSubgroup (N (n j)) (C.m j) →* (∀ k, ↥(N (d k))),
              ∀ u, α (fun k => (axis u k).val) = Pi.mulSingle j u.val ∧
                ∏ k, χ (d k) (axis u k) = cycleCharacter (N (n j)) (C.m j) (χ (n j)) u

end Langlands.Endoscopy.Tempered
