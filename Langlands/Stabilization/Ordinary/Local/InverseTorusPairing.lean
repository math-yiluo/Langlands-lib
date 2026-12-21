import Langlands.Endoscopy.TransferFactor.Invariant

/-! # Inverting the dual torus point in the Tate–Nakayama factors -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.TransferFactor
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- Tate–Nakayama inversion, with the quasi-split invariant factor of
Langlands–Shelstad §3.4 evaluated at a strongly regular torus point. -/
def InverseTorusPairingStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K],
    (∀ (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
      ∀ (κ : fixedDual (torusAction F K T)) (c : TorusH1 F K T) (v : ℂˣ),
        HasTorusValue F K T κ⁻¹ c v⁻¹ ↔ HasTorusValue F K T κ c v) ∧
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) (a : AlgebraicFundamentalGroup.Choice F G)
      (γG : affinePoints G (CommAlgCat.of F F))
      (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F)),
      (∀ g : affinePoints G (CommAlgCat.of F K),
        Commute g (torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp γT)) →
        ∃ t, torusPoints F K a t = g) →
      (∀ c d, IsInvariantClass F K a γG γT c → IsInvariantClass F K a γG γT d → c = d) ∧
      ∀ s : Multiplicative (a.lattice K) →* ℂˣ,
        (∀ v, IsDeltaIIIOneValue F K a γG γT s⁻¹ v⁻¹ ↔
          IsDeltaIIIOneValue F K a γG γT s v) ∧
        deltaIIIOne F K a γG γT s⁻¹ = (deltaIIIOne F K a γG γT s)⁻¹

end Langlands.Stabilization.Ordinary.Local
