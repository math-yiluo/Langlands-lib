import Langlands.Endoscopy.Tempered.RationalRootSpace
import Langlands.Endoscopy.Tempered.WeilTransferStatement

/-! # Transfer coefficient from synchronized toral pairings and Lie root spaces -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis TransferFactor Theta GroupScheme GroupScheme.SplitKillingForm

set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 200000

open Classical in
/-- Synchronized forms and corresponding coroot vectors give the same
lengths on the common roots. With the change of first factor, only the
canonical Weil indices and torus epsilon factors remain. -/
def LieWeilTransferStatement : Prop :=
  ∀ {F K X : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    [AddCommGroup X] (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R RH : Finset X),
    IsGaloisRootSet ρ R → IsGaloisRootSet ρ RH → RH ⊆ R → ∀ A, IsADatum ρ R A →
    ∀ (ψ : UnitaryAdditiveCharacter F) {V V' S U U' : Type}
      [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
      [IsModuleTopology F V]
      [AddCommGroup V'] [Module F V'] [FiniteDimensional F V'] [TopologicalSpace V']
      [IsModuleTopology F V']
      [AddCommGroup S] [Module F S] [FiniteDimensional F S] [TopologicalSpace S]
      [IsModuleTopology F S]
      [AddCommGroup U] [Module F U] [FiniteDimensional F U] [TopologicalSpace U]
      [IsModuleTopology F U]
      [AddCommGroup U'] [Module F U'] [FiniteDimensional F U'] [TopologicalSpace U']
      [IsModuleTopology F U']
      (β : LinearMap.BilinForm F V) (β' : LinearMap.BilinForm F V')
      (e : V ≃ₗ[F] S × U) (e' : V' ≃ₗ[F] S × U')
      (M : RationalRootSpace ρ R U) (N : RationalRootSpace ρ RH U'),
      β.SeparatingLeft → β'.SeparatingLeft →
      let L := Additive (lieKernel M.G K)
      let L' := Additive (lieKernel N.G K)
      letI : Module F L := Module.compHom L (algebraMap F K)
      letI : Module F L' := Module.compHom L' (algebraMap F K)
      ∀ (t : S →ₗ[F] L) (t' : S →ₗ[F] L'),
        (∀ s, t s ∈ weightSpace M.i 0) → (∀ s, t' s ∈ weightSpace N.i 0) →
        (∀ x y, algebraMap F K (β x y) =
          M.β (t (e x).1 + M.emb (e x).2) (t (e y).1 + M.emb (e y).2)) →
        (∀ x y, algebraMap F K (β' x y) =
          N.β (t' (e' x).1 + N.emb (e' x).2) (t' (e' y).1 + N.emb (e' y).2)) →
        (∀ s r, β (e.symm (s, 0)) (e.symm (r, 0)) = β' (e'.symm (s, 0)) (e'.symm (r, 0))) →
        (∀ α ∈ RH, ∀ j k, M.D.root j = M.e α → N.D.root k = N.e α →
          (corootVector M.i (M.D.coroot j), corootVector N.i (N.D.coroot k)) ∈
            Submodule.span K (Set.range (fun s => (t s, t' s)))) →
        ∃ (Q : QuadraticForm F U) (Q' : QuadraticForm F U') (b : X → Kˣ),
          M.Canonical Q ∧ N.Canonical Q' ∧ M.Lengths b ∧ N.Lengths b ∧
          ∀ B, M.Lengths B →
            let extra : ℤˣ := ∏ O ∈ (orbits ρ (R \ RH)).filter (fun O => IsSymmetric ρ O.out),
              if IsRootNorm ρ O.out (B O.out) then 1 else -1
            ∀ (εS εT εT' : UnitaryAdditiveCharacter F → ℂˣ) (I I₀ w : ℂˣ),
              (I₀ : ℂ) = (I : ℂ) * ((extra : ℤ) : ℂ) →
              let Δw := (εT ψ : ℂ) / (εT' ψ : ℂ) * (((I * w)⁻¹ : ℂˣ) : ℂ)
              let Δopp := (((I₀ * w)⁻¹ : ℂˣ) : ℂ)
              let γ := weilIndex (fun x => ψ.complex (Q x))
              let γ' := weilIndex (fun x => ψ.complex (Q' x))
              let C := fourierTransferFactor ψ β β' * normalizedNilpotentFactor Δw Δopp 1
              C = γ / γ' * ((εT ψ : ℂ) / (εT' ψ : ℂ)) ∧
                (γ = (εS ψ : ℂ) / (εT ψ : ℂ) → γ' = (εS ψ : ℂ) / (εT' ψ : ℂ) → C = 1)

end Langlands.Endoscopy.Tempered
