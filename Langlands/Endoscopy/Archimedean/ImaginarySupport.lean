import Langlands.Endoscopy.Archimedean.CompactInterpolation
import Langlands.Endoscopy.Archimedean.SpectralRows
import Langlands.Endoscopy.Archimedean.LiftTwist

/-! # Inducing support on the imaginary axis -/

noncomputable section

namespace Langlands.Endoscopy.Archimedean.PW.Levi

open CompactTransfer

universe l x i b c z j a t

namespace Characters

variable {L : Type l} {X : Type x} (C : L → Characters.{x,i,b,c,z} X)
  {J : L → Type j} {Δ : Type a} {E : Type t} [AddCommGroup E] [Module ℂ E]

/-- Evaluate the same transform on a second basis at imaginary parameters
only, with discrete labels given by the inducing data. -/
def inducing (B : ∀ a, (C a).blocks.Coordinates (J a)) (μ : ∀ a, J a → Δ)
    (Φ : E →ₗ[ℂ] Families (data C)) : Spectrum E where
  Point := Σ a, J a × imaginary (C a).blocks.dim
  Label := Δ
  label y := μ y.1 y.2.1
  transform :=
    { toFun f y := traceAt C Φ y.1 ((B y.1).basis y.2.1) y.2.2.val f
      map_add' f g := by
        funext y
        simp only [traceAt, Blocks.Coordinates.extend, map_add, Pi.add_apply]
        erw [map_add ((C y.1).coord.basis.constr ℂ (M' := Parameter (C y.1).blocks.dim → ℂ))]
        rfl
      map_smul' r f := by
        funext y
        simp only [traceAt, Blocks.Coordinates.extend, map_smul, Pi.smul_apply, RingHom.id_apply]
        erw [map_smul ((C y.1).coord.basis.constr ℂ (M' := Parameter (C y.1).blocks.dim → ℂ))]
        rfl }

end Characters

open Characters

/-- Nonvanishing on a local block can be read on either basis, testing just
imaginary twists in the inducing basis. Finite fibres of the two label maps
give a locally finite support comparison. -/
def ImaginarySupportStatement : Prop :=
  ∀ {L : Type l} [Finite L] {X : Type x} (C : L → Characters.{x,i,b,c,z} X)
    {J : L → Type j} (B : ∀ a, (C a).blocks.Coordinates (J a))
    {Δ : Type a} (μ : ∀ a, J a → Δ) {E : Type t} [AddCommGroup E] [Module ℂ E]
    (Φ : E →ₗ[ℂ] Families (data C)),
    (∀ a (ξ : (C a).LocalType) f,
      (∃ i, (C a).coord.label i = ξ ∧ ∃ w, (data C a).read (Φ f a) i w ≠ 0) ↔
      ∃ j, (B a).label j = ξ ∧ ∃ w : imaginary (C a).blocks.dim,
        traceAt C Φ a ((B a).basis j) w.val f ≠ 0) ∧
    ((∀ a δ, {j | μ a j = δ}.Finite) → (∀ a x, {ξ | (C a).ambient ξ = x}.Finite) →
      ∃ K : SupportLink (inducing C B μ Φ) (spectrum (data C) (types C) Φ),
        ∀ δ x, K.relates δ x ↔ ∃ a j, μ a j = δ ∧ (C a).ambient ((B a).label j) = x)

end Langlands.Endoscopy.Archimedean.PW.Levi
