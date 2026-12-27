import Langlands.Endoscopy.Tempered.SymmetricRootPlaneStatement
import Langlands.Endoscopy.Tempered.RootRescalingProductStatement

/-! # Weil rescaling on the symmetric orbits of a root difference -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis TransferFactor

set_option maxHeartbeats 800000

open Classical in
/-- Assemble the quadratic planes over the unordered-pair fields. On the
trace to the base field, rescaling by the transported coefficients has the
same sign as the product of quadratic root characters. -/
def SymmetricRootProductStatement : Prop :=
  ∀ {F K X : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsGalois F K] [AddCommGroup X]
    (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R RH : Finset X), IsGaloisRootSet ρ R →
    ∀ A, IsADatum ρ R A → ∀ b : X → Kˣ, (∀ α ∈ R, b α ∈ pmRootFieldUnits ρ α) →
      let T := (orbits ρ (R \ RH)).filter (fun O => IsSymmetric ρ O.out)
      let ε : ℤˣ := ∏ O ∈ T, if IsRootNorm ρ O.out (b O.out) then 1 else -1
      ∃ E : T → IntermediateField F K,
        (∀ i (x : K), x ∈ E i ↔ ∀ σ : K ≃ₐ[F] K,
          ρ σ i.val.out = i.val.out ∨ ρ σ i.val.out = -i.val.out → σ x = x) ∧
        ∃ _ : ∀ i, FiniteDimensional F (E i),
          letI := fun i => LocalField.FiniteExtension.normedField F (E i)
          ∃ d t : ∀ i, (E i)ˣ,
            (∀ i, (((d i) : E i) : K) = (A i.val.out : K) ^ 2 ∧ ¬ IsSquare (d i : E i) ∧
              ((t i : E i) : K) = (b i.val.out : K)) ∧
            let V := ∀ i, E i × E i
            let N := fun (x : V) i => (x i).1 ^ 2 - (d i : E i) * (x i).2 ^ 2
            CompactOpenExhaustion V ∧
            ∀ (ψ : UnitaryAdditiveCharacter F) (u : ∀ i, (E i)ˣ),
              RootRescaling
                (fun x : V => ψ.complex (∑ i, Algebra.trace F (E i) ((u i : E i) * N x i)))
                (fun x : V => ψ.complex (∑ i, Algebra.trace F (E i)
                  ((u i : E i) * ((t i : E i) * N x i)))) ε

end Langlands.Endoscopy.Tempered
