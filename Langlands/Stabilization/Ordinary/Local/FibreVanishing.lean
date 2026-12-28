import Langlands.Stabilization.Ordinary.Local.FibrePlaceSum
import Langlands.Stabilization.Ordinary.Local.TorusThreePlaces

/-! # The nonidentity fibre labels at a distinguished place -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.GroupScheme.TorusPointsTensorGalois Langlands.Global.AdelicFunctoriality
open Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped Classical

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

open FibreLabel TorusNorm

namespace FibreLabel

variable {F E : Type} [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] {X : Type*} [AddCommGroup X]
    (ρ : Representation ℤ (E ≃ₐ[F] E) X) (Y : Submodule ℤ X)
    (w : ∀ v : FinitePlace F, FinitePlacesAbove E v)

/-- The local relative component group at the selected prolongation. -/
abbrev LocalKappa (v : FinitePlace F) := Kappa (ρ.comp (localMap (w v))) Y

/-- Local label of a globally fixed character. -/
def localLabel (κ : fixedDual ρ) (v : FinitePlace F) : LocalKappa ρ Y w v :=
  label (ρ.comp (localMap (w v))) Y (Elliptic.restrictDual ρ (localMap (w v)) κ)

/-- The finite places in the sum (7.13), selected by the fixed coroot rank. -/
def equalRankPlaces (V : Finset (FinitePlace F)) :=
  V.filter (fun v => relativeRank (ρ.comp (localMap (w v))) Y = relativeRank ρ Y)

end FibreLabel

/-- Local vanishing for every nonidentity label from the isolated sums
at enlarged sets of places, unit identities and local inversion. -/
def FibreVanishingStatement : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left],
    IsSplitTorus (baseChanged F E T).toGrp →
    let ρ := cocharacterLattice.galoisRepresentation F E T
    ∀ (Y : Submodule ℤ (cocharacterLattice (baseChanged F E T))),
      (∀ g, ∀ y ∈ Y, ρ g y ∈ Y) →
    ∀ (P Q U : FullCompletion F E)
      (f : P.w.1.adicCompletion E ≃+* Q.w.1.adicCompletion E)
      (g : P.w.1.adicCompletion E ≃+* U.w.1.adicCompletion E),
      P.Compatible Q f → P.Compatible U g →
      P.v ≠ Q.v → P.v ≠ U.v → Q.v ≠ U.v →
    ∀ (V : Finset (FinitePlace F)) (w : ∀ v : FinitePlace F, FinitePlacesAbove E v),
      P.v ∈ V → Q.v ∈ V → U.v ∈ V →
    ∀ (I : Type*) [Finite I] (χ : I → characterLattice (baseChanged F E T)),
      (∀ i, χ i ≠ 0) →
      let X := fun v : FinitePlace F => affinePoints T.toGrp (CommAlgCat.of F (v.adicCompletion F))
      let A := fun v : FinitePlace F =>
        letI : (w v).1.asIdeal.LiesOver v.asIdeal := (w v).2
        {x : X v | ∀ i, characterValuesAt F E (v.adicCompletion F)
          ((w v).1.adicCompletion E) T x (χ i) ≠ 1}
      letI : ∀ v, TopologicalSpace (X v) := fun v =>
        affinePointsTopologicalSpace T.toGrp (CommAlgCat.of F (v.adicCompletion F))
      ∀ (e : ∀ v, LocalKappa ρ Y w v → X v → ℂ),
      (∀ κ : fixedDual ρ, label ρ Y κ ≠ 1 →
        let k := localLabel ρ Y w κ
        let d := fun v => e v (k v)
        (∀ v ∈ equalRankPlaces ρ Y w V, ContinuousOn (d v) (A v)) ∧
        P.Agree Q T f χ (d P.v) (d Q.v) ∧ P.Agree U T g χ (d P.v) (d U.v) ∧
        (∀ x ∈ P.locus T χ, d P.v x + d P.v x⁻¹ = 0) ∧
        ∀ y, (∀ i, rationalCharacter F E T (χ i) y ≠ 1) →
          (∀ u : FinitePlace E, Outside V u → ∀ ψ,
            u.valuation E (rationalCharacter F E T ψ y : E) = 1) →
          let a := fun v : FinitePlace F => d v (GaloisPoint.extend F (v.adicCompletion F) T.toGrp y)
          ∃ (S : Finset (FinitePlace F)) (B C : FinitePlace F → ℂ), V ⊆ S ∧
            (∑ v ∈ equalRankPlaces ρ Y w S, a v) = 0 ∧
            (∀ v ∈ equalRankPlaces ρ Y w S, v ∉ V → k v ≠ 1 → C v = a v * B v) ∧
            (∀ v ∈ equalRankPlaces ρ Y w S, v ∉ V → k v ≠ 1 →
              (∀ ψ, (w v).1.valuation E (rationalCharacter F E T ψ y : E) = 1) →
              UnitValue v (B v) ∧ C v = 0)) →
      ∀ l : LocalKappa ρ Y w P.v, l ≠ 1 → ∀ x ∈ P.locus T χ, e P.v l x = 0

end Langlands.Stabilization.Ordinary.Local
