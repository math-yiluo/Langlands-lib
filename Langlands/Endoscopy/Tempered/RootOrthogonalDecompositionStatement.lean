import Langlands.Endoscopy.Tempered.RationalRootSpace

/-! # Orthogonality of the torus and rational root space -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open GroupScheme TransferFactor

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 200000

/-- Compare a rational bilinear form with the geometric pairing using
zero-weight and root vectors. The toral summand is nonsingular. -/
def RootOrthogonalDecompositionStatement : Prop :=
  ∀ {F K X W S V : Type} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
    [AddCommGroup X] [AddCommGroup W] [Module F W] [AddCommGroup S] [Module F S]
    [AddCommGroup V] [Module F V] (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R : Finset X),
    IsGaloisRootSet ρ R → ∀ (M : RationalRootSpace ρ R W)
      (β : LinearMap.BilinForm F V) (e : V ≃ₗ[F] S × W), β.SeparatingLeft →
    let L := Additive (lieKernel M.G K)
    letI : Module F L := Module.compHom L (algebraMap F K)
    ∀ t : S →ₗ[F] L, (∀ s, t s ∈ weightSpace M.i 0) →
      (∀ x y, algebraMap F K (β x y) =
        M.β (t (e x).1 + M.emb (e x).2) (t (e y).1 + M.emb (e y).2)) →
      (∀ s w, β (e.symm (s, 0)) (e.symm (0, w)) = 0) ∧
      ∃ qS : QuadraticForm F S, qS.polarBilin.SeparatingLeft ∧
        (∀ s, qS s = β (e.symm (s, 0)) (e.symm (s, 0)) / 2) ∧
        ∀ q, M.Restriction q → ∀ x, β x x / 2 = qS (e x).1 + q (e x).2

end Langlands.Endoscopy.Tempered
