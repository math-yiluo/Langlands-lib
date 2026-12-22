import Langlands.Endoscopy.Tempered.BlockRegroupingStatement
import Langlands.Endoscopy.Tempered.ExtensionDeterminationStatement
import Langlands.Representation.Tensor.FiniteProperties

/-! # Repeated cycle models for a fixed class of signed Levi blocks -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory Whittaker FiniteTensor

universe i g v h x

/-- A signed product action has a single system of cycle charts for all
fixed irreducible tensor classes. Each class in these charts is a product of
repeated models, with the first slot of each cycle as its representative. -/
def SignedCycleModelsStatement : Prop :=
  ∀ {I : Type i} [Fintype I] (d : I → ℕ) (σ : Equiv.Perm I)
    (size : ∀ k, d (σ k) = d k) (ε : I → ZMod 2)
    {H : ℕ → Type g} [∀ r, Group (H r)] [∀ r, TopologicalSpace (H r)]
    [∀ r, IsTopologicalGroup (H r)] [∀ r, T2Space (H r)]
    [∀ r, LocallyCompactSpace (H r)] [∀ r, SecondCountableTopology (H r)]
    [∀ r, MeasurableSpace (H r)] [∀ r, BorelSpace (H r)]
    (T : ∀ r, H r ≃ₜ* H r), (∀ r, Function.Involutive (T r)) →
    let S := permuteBlocks d σ size ε (H := H) (fun r => T r)
    ∃ (C : CycleCoordinates I) (n : Fin C.n → ℕ) (hd : ∀ j k, d (C.pos ⟨j,k⟩) = n j)
      (β : (∀ k, H (d k)) ≃ₜ* (∀ j, Fin (C.m j + 1) → H (n j)))
      (θ : ∀ j, (Fin (C.m j + 1) → H (n j)) ≃* (Fin (C.m j + 1) → H (n j)))
      (κ : ∀ j, H (n j) ≃ₜ* H (d (C.pos ⟨j,0⟩))),
      (∀ j, C.change j 0 = 0 ∧ C.sign j = ∑ k, ε (C.pos ⟨j,k⟩)) ∧
      (∀ j k, σ (C.pos ⟨j,k⟩) = C.pos ⟨j,finRotate (C.m j + 1) k⟩) ∧
      (∑ k, ε k * (d k : ZMod 2)) = ∑ j, C.sign j * (n j : ZMod 2) ∧
      (∀ j x, cast (congrArg H (hd j 0)) (κ j x) = x) ∧
      (∀ a j k, β a j k = flipBy (T (n j)) (C.change j k)
        (cast (congrArg H (hd j k)) (a (C.pos ⟨j,k⟩)))) ∧
      (∀ a j, β (S a) j = θ j (β a j)) ∧
      (∀ j a k, θ j a k = if k = Fin.last (C.m j) then
        flipBy (T (n j)) (C.sign j) (a (finRotate (C.m j + 1) k))
        else a (finRotate (C.m j + 1) k)) ∧
      (∀ (μ : ∀ r, Measure (H r)) [∀ r, (μ r).IsHaarMeasure],
        (Measure.pi fun k => μ (d k)).map β =
          Measure.pi fun j => Measure.pi fun _ : Fin (C.m j + 1) => μ (n j)) ∧
      (∀ (N : ∀ r, Subgroup (H r)) (χ : ∀ r, N r →* ℂˣ),
        (∀ r, PreservesCharacter (T r).toMonoidHom (N r) (χ r)) →
        (∀ a : ∀ k, ↥(N (d k)), ∀ j, β (fun k => (a k).val) j ∈ cycleSubgroup (N (n j)) (C.m j)) ∧
        ∀ j, ∃ axis : cycleSubgroup (N (n j)) (C.m j) →* (∀ k, ↥(N (d k))),
          ∀ u, β (fun k => (axis u k).val) = Pi.mulSingle j u.val ∧
            ∏ k, χ (d k) (axis u k) = cycleCharacter (N (n j)) (C.m j) (χ (n j)) u) ∧
      ∀ {L : Type h} [Group L] (s : L ≃* L) (α : L ≃* (∀ k, H (d k))),
        (∀ z, α (s z) = S (α z)) →
      ∀ {V : I → Type v} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
        (ρ : ∀ k, Representation ℂ (H (d k)) (V k)),
        (∀ k, IsAdmissible (ρ k) ∧ (ρ k).IsIrreducible) →
      ∀ {X : Type x} [AddCommGroup X] [Module ℂ X] (π : Representation ℂ L X)
        (_ : π.Equiv ((external ρ).comp α.toMonoidHom)) (_ : Representation.Equiv (π.comp s.symm.toMonoidHom) π),
        let τ : ∀ j, Representation ℂ (H (n j)) (V (C.pos ⟨j,0⟩)) :=
          fun j => (ρ (C.pos ⟨j,0⟩)).comp (κ j).toMonoidHom
        let R := fun j => external (fun _ : Fin (C.m j + 1) => τ j)
        Nonempty (π.Equiv ((external R).comp (α.trans β.toMulEquiv).toMonoidHom)) ∧
        ∀ j, IsAdmissible (τ j) ∧ (τ j).IsIrreducible ∧ IsAdmissible (R j) ∧ (R j).IsIrreducible ∧
          Nonempty (Extension (if C.sign j = 0 then MulEquiv.refl _ else (T (n j)).toMulEquiv) (τ j)) ∧
          ∀ (N : ∀ r, Subgroup (H r)) (χ : ∀ r, N r →* ℂˣ),
            let k := C.pos ⟨j,0⟩
            Module.finrank ℂ (functionals (N (n j)) (χ (n j)) (τ j)) =
              Module.finrank ℂ (functionals (N (d k)) (χ (d k)) (ρ k))

end Langlands.Endoscopy.Tempered
