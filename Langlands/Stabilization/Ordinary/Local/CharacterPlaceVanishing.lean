import Langlands.Stabilization.Ordinary.Local.FullPlaceTopology
import Langlands.Stabilization.Ordinary.Local.TorusCoordinateRegularity
import Langlands.Stabilization.Ordinary.Local.TorusValuations

/-! # Three-place vanishing in character coordinates -/

open CategoryTheory Langlands.Tate Langlands.Global Langlands.ClassFieldTheory.Local
open scoped MonoidalCategory NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

open TorusNorm

universe u v z

/-- An odd local function vanishes if three copies and a function of the
remaining coordinates sum to zero on bounded regular rational tensors. -/
def CharacterPlaceVanishingStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype (E ≃ₐ[F] E)]
    (V : Finset (FinitePlace F)) (W : Finset (FinitePlace E))
    (M D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) [Module.Free IntegralScalar.{u} D]
    (P Q U : FullPlace M), P.Matches Q → P.Matches U →
    P.w.1 ≠ Q.w.1 → P.w.1 ≠ U.w.1 → Q.w.1 ≠ U.w.1 →
    P.v ∈ V → Q.v ∈ V → U.v ∈ V → P.w.1 ∉ W → Q.w.1 ∉ W → U.w.1 ∉ W →
    (∀ w ∈ W, w.under (𝓞 F) ∈ V) →
    ∀ (T : Type v) [AddCommGroup T] (t : (M ⊗ D).ρ.invariants ≃+ T)
      (ι : Type z) [Finite ι] (φ : ι → D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u}),
      (∀ i, φ i ≠ 0) →
      letI : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
      letI := P.characterTopology t
      let A := regular (fun i => tensorCharacter P.q t (φ i))
      let b := (coordinates D W).rangeRestrict
      ∀ (e : T → ℂ) (k : (coordinates D W).range → ℂ), ContinuousOn e A →
        ContinuousOn k {r | r.val ∈ regularComponents (D := D) W φ} →
        (∀ x ∈ A, e x + e (-x) = 0) →
        (∀ a ∈ rationalRegular (D := D) φ, let x := principal D a
          outsideValues D V x = 0 → e (P.readAt t x) + e (Q.readAt t x) +
            e (U.readAt t x) + k (b x) = 0) →
        ∀ x ∈ A, e x = 0

end Langlands.Stabilization.Ordinary.Local
