import Langlands.Endoscopy.TwistedTransferFactor.MappedEmbedding

/-! # The comparison cocycle for the two scaled embeddings -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor

open TransferFactor Parameter
universe u v y

/-- The larger dual torus in the ambient group over W. Its image is the centralizer
of the smaller torus inside the kernel of the projection. -/
structure RatioTorus {W : Type u} [Group W] {A : Type v} [Group A] {Y : Type u}
    [AddCommGroup Y] (π : A →* W) (i : (Multiplicative Y →* ℂˣ) →* A)
    (B : Type y) [CommGroup B] where
  k : B →* A
  ι : (Multiplicative Y →* ℂˣ) →* B
  injective : Function.Injective k
  factors : ∀ t, k (ι t) = i t
  kernel : ∀ t, π (k t) = 1
  centralizer_le : ∀ g, π g = 1 → (∀ t, g * i t = i t * g) → g ∈ k.range

namespace RatioTorus

variable {W : Type u} [Group W] {A : Type v} [Group A] {Y : Type u} [AddCommGroup Y]
  {π : A →* W} {i : (Multiplicative Y →* ℂˣ) →* A} {B : Type y} [CommGroup B]
  (T : RatioTorus π i B)

/-- Order the embeddings as in the comparison in the twisted third factor. -/
def IsRatio (g h : W →* A) (a : W → B) : Prop := ∀ w, h w = T.k (a w) * g w

/-- The action on the larger torus induced by a section. -/
def Acts (g : W →* A) (α : W →* MulAut B) : Prop :=
  ∀ w t, g w * T.k t * (g w)⁻¹ = T.k (α w t)

end RatioTorus

/-- Existence and uniqueness of the ratio, the cocycle law for the induced action,
and the effect of a change of Weil χ-data for both scaled systems. -/
def EmbeddingRatioStatement : Prop :=
  ∀ {F K W V X Y : Type u} [Field F] [Field K] [Algebra F K] [Group W]
    [AddCommGroup V] [AddCommGroup X] [AddCommGroup Y] {n₁ n₂ : ℕ}
    {q : W →* (K ≃ₐ[F] K)} {ρ : Representation ℤ (K ≃ₐ[F] K) V}
    {τ : Representation ℤ (K ≃ₐ[F] K) X} {τY : Representation ℤ (K ≃ₐ[F] K) Y}
    {L : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ} {R : Finset V} {N : V → X} {m₁ m₂ : V → ℕ}
    {j₁ : (Multiplicative Y →* ℂˣ) →* ComplexGL n₁} {j₂ : (Multiplicative Y →* ℂˣ) →* ComplexGL n₂}
    {M₁ : NormModel q τ τY L R N m₁ j₁} {M₂ : NormModel q τ τY L R N m₂ j₂}
    {A : Type v} [Group A] {π : A →* W} {i : (Multiplicative Y →* ℂˣ) →* A}
    {B : Type y} [CommGroup B] (T : RatioTorus π i B) (G : M₁.InAmbient π i) (H : M₂.InAmbient π i),
    SignedIndex ρ τ R m₁ (scaledRoot N m₁) → SignedIndex ρ τ R m₂ (scaledRoot N m₂) →
    ∀ (C : OrbitChoices V W), IsChiChoice q ρ R C.reps C.S C.v₀ C.v₁ →
    ∀ χ, IsWeilChiDatum q ρ R χ → ∀ g h, G.Represents χ g → H.Represents χ h →
      (∃! a, T.IsRatio g h a) ∧ ∀ a, T.IsRatio g h a →
        (∀ α, T.Acts g α → T.Acts h α ∧ (∀ w t, α w (T.ι t) = T.ι (dualAct q τY w t)) ∧
          ∀ w v, a (w * v) = a w * α w (a v)) ∧
        ∀ χ', IsWeilChiDatum q ρ R χ' → ∀ g' h' a',
          G.Represents χ' g' → H.Represents χ' h' → T.IsRatio g' h' a' →
          let ζ := fun x w => χ' x w / χ x w
          let z₁ := C.imageProduct q τ L R N ζ m₁
          let z₂ := C.imageProduct q τ L R N ζ m₂
          ∃ t, ∀ w, a' w = T.ι ((z₂ / z₁) w * (dualAct q τY w t * t⁻¹)) * a w

end Langlands.Endoscopy.TwistedTransferFactor
