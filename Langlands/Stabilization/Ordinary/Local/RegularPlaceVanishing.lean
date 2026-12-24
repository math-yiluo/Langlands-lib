import Langlands.Stabilization.Ordinary.Local.FullPlaceVanishing
import Langlands.Stabilization.Ordinary.Local.TorusTruncation
import Langlands.Stabilization.Ordinary.Local.RegularNormTensor

/-! # Vanishing on the regular set with boundedness imposed by valuations -/

open CategoryTheory Langlands.Tate Langlands.Global
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Local
open scoped MonoidalCategory NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

open TorusNorm

universe u v w z

/-- The three-place argument on the complement of character kernels, with
the sum identity required only on bounded regular principal tensors. -/
def RegularPlaceVanishingStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype (E ≃ₐ[F] E)]
    (V : Finset (FinitePlace F)) (S : Finset (FinitePlace E))
    (M D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) [Module.Free IntegralScalar.{u} D]
    (P Q U : FullPlace M), P.Matches Q → P.Matches U →
    P.w.1 ≠ Q.w.1 → P.w.1 ≠ U.w.1 → Q.w.1 ≠ U.w.1 →
    ∀ (T : Type v) (R : Type w) [AddCommGroup T] [AddCommGroup R]
      [TopologicalSpace T] [TopologicalSpace R] [IsTopologicalAddGroup T] [IsTopologicalAddGroup R]
      (t : (M ⊗ D).ρ.invariants ≃+ T) (b : (adelic D).ρ.invariants →+ R),
      P.Retained S t b → Q.Retained S t b → U.Retained S t b →
      (∀ d : D, Continuous (fun x : Ideles E =>
        b (normToInvariants (adelic D) (TorusNorm.pure D x d)))) →
      (∀ w ∈ S, w.under (𝓞 F) ∈ V) → Supported S b →
      letI : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
      ∀ (ι : Type z) [Finite ι] (φ : ι → D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u}),
        (∀ i, φ i ≠ 0) → (∀ i, Continuous (tensorCharacter P.q t (φ i))) →
        let A := regular (fun i => tensorCharacter P.q t (φ i))
        ∀ (B : Set R), IsOpen B →
          (∀ a : (unitsRepresentation F E ⊗ D).ρ.invariants,
            P.readAt t (principal D a) ∈ A → b (principal D a) ∈ B) →
          ∀ (e : T → ℂ) (k : R → ℂ), ContinuousOn e A → ContinuousOn k B →
            (∀ x ∈ A, e x + e (-x) = 0) →
            (∀ a : (unitsRepresentation F E ⊗ D).ρ.invariants,
              let x := principal D a
              outsideValues D V x = 0 → P.readAt t x ∈ A → Q.readAt t x ∈ A →
              U.readAt t x ∈ A → e (P.readAt t x) + e (Q.readAt t x) + e (U.readAt t x) +
                k (b x) = 0) →
            ∀ x ∈ A, e x = 0

end Langlands.Stabilization.Ordinary.Local
