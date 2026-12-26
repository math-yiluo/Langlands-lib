import Langlands.Endoscopy.Cover.RootChiParameter
import Langlands.Endoscopy.TransferFactor.ChiCochainCoboundary

/-! # Absolute Galois labels and continuous classical χ-cochains -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.TransferFactor
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u

/-- The absolute gauge cocycle of a based pairing, evaluated on the actual
cocharacter lattice of the torus. -/
def HasTitsLabel {F K : Type u} [Field F] [Field K] [Algebra F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type u} [Fintype I]
    (P : SplitPairing F K T I) (b : P.Base) (t : TwoCocycle (torusAction F K T)) : Prop :=
  ∀ s r, TwoCocycle.eval _ t (s, r) = gaugeTwoCocycle (characterLattice.galoisRepresentation F K T)
    P.toLinearMap (pairingRootFinset P) (basePositive P b) s r

/-- Each choice of LS transversals gives a continuous parameter cochain for
the same absolute two-torsion label and the corresponding double pushout. -/
def TitsParameterStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp →
    ∀ (I : Type u) [Fintype I] (P : SplitPairing F K T I) (b : P.Base),
      let ρ := characterLattice.galoisRepresentation F K T
      let τ := torusAction F K T
      let R := pairingRootFinset P
      P.toLinearMap = latticePairing ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) →
      IsGaloisRootPairing ρ τ P →
      (∃! t, HasTitsLabel P b t) ∧
      ∀ t, HasTitsLabel P b t → t ^ 2 = 1 ∧
        (∃! x : PontryaginDual (TwoCocycle τ) →ₜ* rootsOfUnity 2 ℂ, Represents τ x t) ∧
        ∀ (W : Type u) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
          (q : W →ₜ* (K ≃ₐ[F] K)) (χ : splitCharacters F K T → W → ℂˣ),
          IsContinuousWeilChiDatum q.toMonoidHom ρ R χ →
          ∀ Λ S v₀ v₁, IsChiChoice q.toMonoidHom ρ R Λ S v₀ v₁ →
            ∃! c : ParameterCochain t q, ∀ w, AnalyticDual.character τ (c.val w) =
              chiCochain q.toMonoidHom ρ P.toLinearMap R χ (basePositive P b) Λ S v₀ v₁ w

end Langlands.Endoscopy.Cover
