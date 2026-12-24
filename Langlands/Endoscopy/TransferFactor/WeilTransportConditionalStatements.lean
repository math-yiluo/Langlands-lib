import Langlands.Endoscopy.TransferFactor.WeilRelativeSteps

/-! # Langlands–Shelstad Theorem 3.7.A, transport step, Weil-type group: conditional statements

Langlands–Shelstad, *On the definition of transfer factors*, Theorem 3.7.A and its proof: `Δ_0`
does not change when the admissible embedding `T_H → T` is replaced by another one. This module
states three propositions, in the namespace `Langlands.Endoscopy.TransferFactor.Weil`, for the data
of `Weil.IsQuasiSplitTransferData` (module
`Langlands.Endoscopy.TransferFactor.WeilRelativeStatements`):

* `DeltaIDeltaIIIOneTransportStatement`: along isomorphisms satisfying `IsChoiceTransport`, the
  `a`-data and `s_T` of the choices `c`, carried to the torus `T'` of `c'`, make every product
  `Δ_I Δ_III₁` of values for `c` such a product for `T'` (LS Lemmas 3.2.B and 3.4.A);
* `DeltaZeroAlongTransportReductionStatement`: this proposition and
  `Weil.DeltaIIITwoChoiceCocycleClassStatement` imply the step
  `Weil.DeltaZeroAlongTransportStatement` of the module
  `Langlands.Endoscopy.TransferFactor.WeilRelativeSteps`;
* `DeltaZeroTransportConditionalStatement`: the transport step `Weil.DeltaZeroTransportStatement`
  of the module `Langlands.Endoscopy.TransferFactor.WeilRelativeSteps` follows from
  `Weil.DeltaIChoiceValueEqStatement`, `Weil.DeltaIIITwoChoiceValueEqStatement` and
  `Weil.DeltaIIITwoChoiceCocycleClassStatement`.

The module states these propositions and does not prove them.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- For quasi-split `G`, data satisfying `Weil.IsQuasiSplitTransferData`, a strongly regular `γ_G`,
admissible choices `c`, `c'` for `(γ_H, γ_G)` satisfying the centralizer conditions of
`Weil.DeltaZeroTorusTransportStatement`, and isomorphisms `φ : T ≅ T'`, `φ_sc`, `ψ` satisfying
`IsChoiceTransport`: carry the `a`-data of `c` to `T'` by `α' ↦ a_{α' ∘ φ}` and `s_T` to
`s_T ∘ φ⁻¹ ∈ Hom(X_*(T'), ℂ^×)`. Then for all values `v₁` of `Δ_I` and `v₃` of `Δ_III₁` for `c`
there are values `v₁'` of `Δ_I` and `v₃'` of `Δ_III₁` for `T'` with these `a`-data and this `s_T`
such that `v₁' v₃' = v₁ v₃` (LS Lemmas 3.2.B and 3.4.A). -/
def DeltaIDeltaIIIOneTransportStatement : Prop :=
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
    Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c c' : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c' →
      CentralizerLeTorus F K (choiceWithTorus a₀ c.inclusion c.isMaximal) c.image →
      CentralizerLeTorus F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) c'.image →
      CentralizerLeImage F K c.inclusionH γH → CentralizerLeImage F K c'.inclusionH γH →
      ∀ (h h' : affinePoints a₀.cover (CommAlgCat.of F K)) (φ : c.torus ≅ c'.torus)
        (φsc : (choiceWithTorus a₀ c.inclusion c.isMaximal).scTorus ≅
          (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scTorus)
        (ψ : c.torusH ≅ c'.torusH),
        IsChoiceTransport a₀ γG c c' h h' φ φsc ψ →
      ∀ v₁ v₃ : ℂˣ,
        IsDeltaIValue F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT v₁ →
        IsDeltaIIIOneValue F K (choiceWithTorus a₀ c.inclusion c.isMaximal) γG c.image c.sT v₃ →
        ∃ v₁' v₃' : ℂˣ,
          IsDeltaIValue F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) dsc
              (fun α => c.aData ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom ≫ α))
              (c.sT.comp (cocharacterMap F K φ.inv).toMultiplicative) v₁' ∧
            IsDeltaIIIOneValue F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) γG c'.image
              (c.sT.comp (cocharacterMap F K φ.inv).toMultiplicative) v₃' ∧
            v₁' * v₃' = v₁ * v₃

/-- The step `Weil.DeltaZeroAlongTransportStatement` of the transport step of Langlands–Shelstad
Theorem 3.7.A follows from the transport of `Δ_I Δ_III₁`
(`Weil.DeltaIDeltaIIIOneTransportStatement`) and from
`Weil.DeltaIIITwoChoiceCocycleClassStatement`, whose first part says that the functions `a` of LS
§3.5 for admissible choices are 1-cocycles of `W` in `T̂`. -/
def DeltaZeroAlongTransportReductionStatement : Prop :=
  Weil.DeltaIDeltaIIIOneTransportStatement.{u} →
    Weil.DeltaIIITwoChoiceCocycleClassStatement.{u} → Weil.DeltaZeroAlongTransportStatement.{u}

/-- The transport step of Langlands–Shelstad Theorem 3.7.A, `Weil.DeltaZeroTransportStatement`,
follows from the uniqueness of `Δ_I` values (`Weil.DeltaIChoiceValueEqStatement`) and of `Δ_III₂`
values (`Weil.DeltaIIITwoChoiceValueEqStatement`) of admissible choices and from
`Weil.DeltaIIITwoChoiceCocycleClassStatement`. -/
def DeltaZeroTransportConditionalStatement : Prop :=
  Weil.DeltaIChoiceValueEqStatement.{u} → Weil.DeltaIIITwoChoiceValueEqStatement.{u} →
    Weil.DeltaIIITwoChoiceCocycleClassStatement.{u} → Weil.DeltaZeroTransportStatement.{u}

end Langlands.Endoscopy.TransferFactor.Weil
