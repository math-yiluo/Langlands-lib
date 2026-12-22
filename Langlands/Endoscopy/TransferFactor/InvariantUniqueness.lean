import Langlands.Endoscopy.TransferFactor.Invariant

/-! # The value of `Δ_III₁` is unique

Langlands–Shelstad (3.4) define `Δ_III₁(γ_H, γ_G) = ⟨inv(γ_H, γ_G), s_T⟩⁻¹`, where
`inv(γ_H, γ_G) ∈ H¹(F, T_sc)` is the class of `σ ↦ h σ(h)⁻¹` for any `h ∈ G_sc(K)` with
`h γ_G h⁻¹ = γ_T`. The class does not depend on `h` when the centralizer of `γ_T` in `G(K)` is
`T(K)`, as for strongly regular `γ_T`. `deltaIIIOne` picks a value satisfying
`IsDeltaIIIOneValue`; `DeltaIIIOneValueEqStatement` says that under that centralizer condition it
equals every such value.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

/-- The centralizer in `G(K)` of the image of `γ_T ∈ T(F)` lies in `T(K)`, where `T` is the
maximal torus of the choice `a`. -/
def CentralizerLeTorus (F K : Type u) [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F)) : Prop :=
  ∀ g : affinePoints G (CommAlgCat.of F K),
    g * torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp γT) =
        torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp γT) * g →
      g ∈ (torusPoints F K a).range

/-- Langlands–Shelstad (3.4), quasi-split `G`: when the centralizer of `γ_T` in `G(K)` lies in
`T(K)`, every value `v` of `Δ_III₁(γ_H, γ_G) = ⟨inv(γ_H, γ_G), s_T⟩⁻¹` is `deltaIIIOne`. In
particular `Δ_III₁` has at most one value. -/
def DeltaIIIOneValueEqStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) (a : AlgebraicFundamentalGroup.Choice F G)
    (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (sT : Multiplicative (a.lattice K) →* ℂˣ) (v : ℂˣ),
    CentralizerLeTorus F K a γT →
      IsDeltaIIIOneValue F K a γG γT sT v → deltaIIIOne F K a γG γT sT = v

end Langlands.Endoscopy.TransferFactor
