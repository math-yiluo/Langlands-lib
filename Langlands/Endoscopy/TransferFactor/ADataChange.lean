import Langlands.Endoscopy.TransferFactor.RelativeSteps

/-! # The change of `a`-data: the factor of Langlands–Shelstad Lemma 3.2.C (statements)

Langlands–Shelstad, *On the definition of transfer factors*, Lemma 3.2.C (with the computation of
Lemma 3.2.D) and Lemma 3.3.C: when the `a`-data `{a_α}` are replaced by `{a'_α}`, with
`b_α = a'_α / a_α`, the factor `Δ_I` is multiplied by `∏ χ_α(b_α)` and the factor `Δ_II` by
`∏ χ_α(b_α)⁻¹`, the products running over representatives `α` of the symmetric Galois orbits of
roots outside `H`. This module defines that product (`aDataChangeFactor`) and states:

* `DeltaIADataChangeStatement`: the change of `Δ_I` (Lemmas 3.2.C and 3.2.D), for the choices of
  `Langlands.Endoscopy.TransferFactor.Relative`;
* `DeltaZeroADataChangeReductionStatement`: the change of `Δ_I` implies
  `DeltaZeroADataChangeStatement`, the a-data step of the proof of Theorem 3.7.A.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

section Factor

variable {F : Type*} {K : Type*} [Field F] [Field K] [Algebra F K]
variable {X : Type*} [AddCommGroup X]

open Classical in
/-- The factor `∏ χ_α(a'_α / a_α)` of Langlands–Shelstad Lemmas 3.2.C and 3.3.C: the product over
the symmetric Galois orbits `O` of `R \ RH` (the roots outside `H`) of `χ_α(a'_α / a_α)`, with
`α = O.out` the representative chosen by `Quotient.out`. -/
def aDataChangeFactor (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R RH : Finset X)
    (χ : X → Kˣ → ℂˣ) (a a' : X → Kˣ) : ℂˣ :=
  ∏ O ∈ (orbits ρ (R \ RH)).filter (fun O => IsSymmetric ρ O.out), χ O.out (a' O.out / a O.out)

end Factor

universe u

/-- The change of `Δ_I` under a change of `a`-data (Langlands–Shelstad, Lemma 3.2.C with the
computation of Lemma 3.2.D), for quasi-split `G`: if the choices `c` and the choices obtained from
`c` by replacing the `a`-data `c.aData` by `aData` are both admissible for `(γ_H, γ_G)`, then
`Δ_I` for `aData` is `Δ_I` for `c.aData` times `∏ χ_α(aData_α / c.aData_α)`, the product over
the symmetric Galois orbits of roots of `T` outside `H` (`aDataChangeFactor`), with the χ-data
`c.chi`. -/
def DeltaIADataChangeStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n),
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H) (aData : splitCharacters F K c.torus → Kˣ),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG { c with aData := aData } →
      deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc aData c.sT =
        deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT *
          aDataChangeFactor (characterLattice.galoisRepresentation F K c.torus)
            (rootFinset K c.inclusion) (rootFinsetFrom K c.inclusion c.inclusionH c.embedding)
            c.chi c.aData aData

/-- The change of `Δ_I` under a change of `a`-data (`DeltaIADataChangeStatement`) implies the
a-data step `DeltaZeroADataChangeStatement` of Langlands–Shelstad's proof of Theorem 3.7.A: the
change of `Δ_II` (Lemma 3.3.C) cancels it, and the other three factors do not involve the
`a`-data. -/
def DeltaZeroADataChangeReductionStatement : Prop :=
  DeltaIADataChangeStatement.{u} → DeltaZeroADataChangeStatement.{u}

end Langlands.Endoscopy.TransferFactor
