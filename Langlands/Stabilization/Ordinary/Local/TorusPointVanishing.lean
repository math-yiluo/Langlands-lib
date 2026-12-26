import Langlands.Stabilization.Ordinary.Local.TorusPrincipalPoints
import Langlands.Stabilization.Ordinary.Local.CharacterPlaceVanishing

/-! # The three-place argument on rational and local points of a torus -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Tate Langlands.Global
open Langlands.GroupScheme.TorusPointsTensorGalois Langlands.ClassFieldTheory.Local
open scoped CategoryTheory.MonObj MonoidalCategory NumberField
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

open TorusNorm

universe u z

/-- Three matching places give a vanishing criterion for a function on
local torus points, using the images of rational points under completion. -/
def TorusPointVanishingStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype (E ≃ₐ[F] E)]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left],
    IsSplitTorus (baseChanged F E T).toGrp →
    ∀ (M : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)),
    let D := latticeRepresentation F E T
    ∃ (r : (unitsRepresentation F E ⊗ D).ρ.invariants ≃+
        Additive (affinePoints T.toGrp (CommAlgCat.of F F)))
      (t : ∀ P : FullPlace M, (M ⊗ D).ρ.invariants ≃+
        Additive (affinePoints T.toGrp (CommAlgCat.of F (P.v.adicCompletion F)))),
    (∀ a, (GaloisPoint.extend F E T.toGrp).toAdditive (r a) = coefficientEvaluation F E T a.val) ∧
    (∀ P : FullPlace M, letI : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
      ∀ b, (GaloisPoint.relativeExtend F (P.v.adicCompletion F) (P.w.1.adicCompletion E)
        T.toGrp).toAdditive (t P b) = localEvaluation F E (P.v.adicCompletion F)
          (P.w.1.adicCompletion E) T P.dec M P.q b.val) ∧
    ∀ (V : Finset (FinitePlace F)) (W : Finset (FinitePlace E)) (P Q U : FullPlace M),
      P.Matches Q → P.Matches U → P.w.1 ≠ Q.w.1 → P.w.1 ≠ U.w.1 → Q.w.1 ≠ U.w.1 →
      P.v ∈ V → Q.v ∈ V → U.v ∈ V → P.w.1 ∉ W → Q.w.1 ∉ W → U.w.1 ∉ W →
      (∀ w ∈ W, w.under (𝓞 F) ∈ V) →
      ∀ (I : Type z) [Finite I] (φ : I → D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u}),
      (∀ i, φ i ≠ 0) →
      letI : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
      letI := P.characterTopology (t P)
      let A := regular (fun i => tensorCharacter P.q (t P) (φ i))
      let loc := fun H : FullPlace M => (GaloisPoint.extend F (H.v.adicCompletion F) T.toGrp).toAdditive
      ∀ (e : Additive (affinePoints T.toGrp (CommAlgCat.of F (P.v.adicCompletion F))) → ℂ)
        (k : (coordinates D W).range → ℂ), ContinuousOn e A →
        ContinuousOn k {y | y.val ∈ regularComponents (D := D) W φ} →
        (∀ x ∈ A, e x + e (-x) = 0) →
        (∀ y, r.symm y ∈ rationalRegular (D := D) φ →
          let a := principal D (r.symm y)
          outsideValues D V a = 0 →
          e (loc P y) + e (t P ((t Q).symm (loc Q y))) + e (t P ((t U).symm (loc U y))) +
            k ((coordinates D W).rangeRestrict a) = 0) →
        ∀ x ∈ A, e x = 0

end Langlands.Stabilization.Ordinary.Local
