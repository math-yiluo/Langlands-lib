import Langlands.Endoscopy.TransferFactor.RelativeStatements

/-! # The cocycle `a` of `Δ_III₂` at admissible choices: cocycle property and class

For admissible choices `c` (Langlands–Shelstad §3, quasi-split `G`), the function `a` of LS §3.5,
defined by `ξ ∘ ξ_{T_H} = a · ξ_T` for χ-data L-embeddings `ξ_T`, `ξ_{T_H}`, is a 1-cocycle of `W`
in `T̂` (LS §2.6: `ξ_T` and `ξ_{T_H}` are homomorphisms), and any two such functions for the data of
`c` are cohomologous (the class does not depend on the choices made in constructing `ξ_T` and
`ξ_{T_H}`, LS §2.5–§2.6).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

/-- Langlands–Shelstad §2.5–§2.6 and §3.5, quasi-split `G`: for admissible choices `c` for
`(γ_H, γ_G)`, every function `a` satisfying `IsDeltaIIITwoCocycle` for the data of `c` is a
1-cocycle of `W` in `T̂`, and any two such functions `a₁`, `a₂` differ by a coboundary:
`a₂(w) = a₁(w) · (w t) t⁻¹` for some `t ∈ T̂`. -/
def DeltaIIITwoChoiceCocycleClassStatement : Prop :=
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
      (c : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      (∀ a, IsDeltaIIITwoCocycle D c.rootDatum c.base c.rootDatumH c.baseH
          (characterLattice.galoisRepresentation F K c.torus)
          (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus
          c.rootHom c.rootHomH s₀ sH a →
        IsDualCocycle q (cocharacterLattice.galoisRepresentation F K c.torus) a) ∧
      ∀ a₁ a₂, IsDeltaIIITwoCocycle D c.rootDatum c.base c.rootDatumH c.baseH
          (characterLattice.galoisRepresentation F K c.torus)
          (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus
          c.rootHom c.rootHomH s₀ sH a₁ →
        IsDeltaIIITwoCocycle D c.rootDatum c.base c.rootDatumH c.baseH
          (characterLattice.galoisRepresentation F K c.torus)
          (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus
          c.rootHom c.rootHomH s₀ sH a₂ →
        ∃ t, ∀ w, a₂ w = a₁ w *
          (dualAct q (cocharacterLattice.galoisRepresentation F K c.torus) w t * t⁻¹)

end Langlands.Endoscopy.TransferFactor
