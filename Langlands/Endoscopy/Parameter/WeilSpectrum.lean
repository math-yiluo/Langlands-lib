import Langlands.Endoscopy.Parameter.BlockGamma
import Langlands.Endoscopy.Parameter.ConjugateTensorOrder
import Langlands.Endoscopy.Parameter.WeilConstituents
import Langlands.Endoscopy.Parameter.WeilParity

/-! # The Weil spectrum of a conjugate tensor product

For bounded Weil-group representations `σ` and `ρ`, trivial on the Deligne factor and
conjugate-self-dual, the Weil spectrum of `ᶜσ ⊗ ρ` lies on the unit circle and is closed
under inversion. When `σ` and `ρ` are irreducible, the eigenvalue `1` occurs exactly
once if `σ ≅ ρ` and not at all otherwise.
-/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure
open scoped Classical

universe u v

/-- Unit modulus, inversion symmetry and the multiplicity of `1` for the Weil spectrum of
`ᶜσ ⊗ ρ`. Without a lift the conjugation is trivial and the duality is ordinary
self-duality. -/
def WeilSpectrumStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
    (lift : Option (QuadraticWeilLift F E)) {h h' : ℕ}
    (σ : LRep nonarchimedean (weilSubgroup F E) h)
    (ρ : LRep nonarchimedean (weilSubgroup F E) h'),
    (∀ x : SL₂, σ.val (1, x) = 1) → (∀ x : SL₂, ρ.val (1, x) = 1) →
    TemperedL σ → TemperedL ρ →
    IsConjugateSelfDual (match lift with
      | none => ConjugationData.untwisted _
      | some s => s.lData) σ.val →
    IsConjugateSelfDual (match lift with
      | none => ConjugationData.untwisted _
      | some s => s.lData) ρ.val →
    let Z := weilSpectrum.{u,v} F E (tensorL (match lift with
      | none => σ
      | some s => s.conjugateL σ) ρ)
    (∀ z ∈ Z, ‖z‖ = 1) ∧ Z.map (·⁻¹) = Z ∧
    ((matrixObject (σ.val.comp (MonoidHom.inl (weilSubgroup F E) SL₂))).IsIrreducible →
      (matrixObject (ρ.val.comp (MonoidHom.inl (weilSubgroup F E) SL₂))).IsIrreducible →
      Z.count 1 = if (∃ (A : Matrix (Fin h') (Fin h) ℂ) (B : Matrix (Fin h) (Fin h') ℂ),
        A * B = 1 ∧ B * A = 1 ∧
          ∀ w : weilSubgroup F E, A * (σ.val (w, 1)).val = (ρ.val (w, 1)).val * A)
        then 1 else 0)

end Langlands.Endoscopy.Parameter
