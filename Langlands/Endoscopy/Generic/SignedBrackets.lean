import Langlands.Endoscopy.Generic.SignedShift
import Langlands.Endoscopy.Generic.SignedTrace

/-! # Commutator pairings in signed triangular coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic

/-- In simultaneous signed and triangular coordinates, the two commutator
forms satisfy the projection, duality and kernel conditions of the twisted
exponential filtration. -/
def SignedBracketsStatement : Prop :=
  ∀ {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (σ : E ≃ₐ[F] E) (_hσ : σ * σ = 1) (n : ℕ)
    {X Y T : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [AddCommGroup T] [Module F T]
    (i : ((X × Y) × T) ≃ₗ[F] Matrix (Fin (n+1)) (Fin (n+1)) E) (q : Module.End F T) (z : T),
    let S := signedAdjoint σ (n+1)
    let P := strictUpperProjection F E (n+1)
    let Z := oppositeUnitShift (n+1) E
    let B := signedTraceForm F E (n+1)
    (∀ y, S (i y) = -i (-y.1,y.2)) → (∀ y, i ((y.1.1,0),q y.2) = P (i y)) → i (0,z) = Z →
    ∃ (β₀ : LinearMap.BilinForm F ((X × Y) × T)) (γ : LinearMap.BilinForm F (X × Y))
      (β : LinearMap.BilinForm F T) (b : (X × Y) × T →+ (X × Y) × T →+ (X × Y) × T)
      (b' : T →+ T →+ T) (d : Module.End F (X × Y)) (d' : Module.End F T),
      (∀ y w, β₀ y w = B (i y) (i w)) ∧ (∀ v w, β v w = B (i (0,v)) (i (0,w))) ∧
      (∀ v, i (0,d' v) = Z * i (0,v) - i (0,v) * Z) ∧
      γ.IsSymm ∧ γ.Nondegenerate ∧ β.IsSymm ∧ β.Nondegenerate ∧
      (∀ y w, i (b y w) = i y * i w - i w * i y) ∧
      (∀ v w, b (0,v) (0,w) = (0,b' v w)) ∧
      (∀ y, β₀ (0,z) y = β z y.2) ∧ (∀ v w, β (d' v) w = β z (b' v w)) ∧
      (∀ y w, β₀ (0,z) (b y w) = γ (d y.1) w.1 + β (d' y.2) w.2) ∧
      (∀ v w, γ (d v) w = -γ (d w) v) ∧ (∀ v w : X × Y, γ (d (v.1,0)) w = γ (d v) (0,w.2)) ∧
      (∀ v, q (q v) = q v) ∧ (∀ v w, β (d' v) w = -β (d' w) v) ∧
      (∀ v w, β (d' (q v)) w = β (d' v) (w - q w)) ∧
      (∀ v, d v = 0 → v.1 = 0) ∧ (∀ v, d' v = 0 → q v = 0) ∧
      (∀ v, q v = 0 → β z v = 0)

end Langlands.Endoscopy.Generic
