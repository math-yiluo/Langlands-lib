import Langlands.Endoscopy.Global.LocalOrbital
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent
import Langlands.Endoscopy.Weighted.OrbitalGerm

/-! # Stable projection and ordinary germs on the group of local points -/

noncomputable section
open Filter Langlands.Global Langlands.Endoscopy.Global
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

universe s

namespace Langlands.Stabilization.Ordinary.Local

/-- Stable summation on normalized orbital integrals. Each representative
contributes once with the ratio of the two discriminant weights. -/
def stableRows {F : Type} [Field F] [NumberField F] {v : Place F} {H : LocalTestData v}
    (μ : H.Measures) (hc : μ.Converges) (R : ∀ i x, H.Representatives i x) :
    Matching (μ.tests hc) (μ.stableTests hc R) where
  regular := Set.univ
  coeff k := ∑ r ∈ (R k.val.1 k.val.2).reps,
    Finsupp.single (Sigma.mk k.val.1 r)
      ((H.weight k.val.1 k.val.2 : ℂ) / (H.weight k.val.1 r : ℂ))

/-- Stable projection is the surjective transfer induced by the identity on
functions. It preserves every geometric class invariant. On the corresponding
local duals its transpose intertwines ordinary germs near the given fiber. -/
def StableOrbitalMatchingStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : Place F) (H : LocalTestData v)
    (μ : H.Measures) (hc : μ.Converges) (R : ∀ i x, H.Representatives i x),
    let A := μ.tests hc
    let B := μ.stableTests hc R
    let m := stableRows μ hc R
    m.Determines ∧ (∀ E : Filter H.Index, Detects B E m.regular) ∧
    ∃ T : A.Q →ₗ[ℂ] B.Q, m.IsTransfer T ∧ (∀ T', m.IsTransfer T' → T' = T) ∧
      (∀ f : H.Test, T (A.classOf f) = B.classOf f) ∧ Function.Surjective T ∧
      ∀ (Y : Type s) (p : H.Index → Y),
        (∀ i (x y : H.Reg i), geometricConjugate (CategoryTheory.Iso.refl (H.C i).G)
          x.val y.val → p ⟨i, y⟩ = p ⟨i, x⟩) →
        (∀ k : m.regular, ∀ z ∈ (m.coeff k).support, p z = p k.val) ∧
        ∀ E : Filter Y, let L := E.comap p
          RowsNear m L L ∧ (geometricAt B L).map T.dualMap ≤ geometricAt A L ∧
          ∀ [FiniteDimensional ℂ (LocalTests A L)] (g : Dist A →ₗ[ℂ] Dist A)
            (h : Dist B →ₗ[ℂ] Dist B), IsGerm A L g → IsGerm B L h →
            ∃ U ∈ L, ∀ δ ∈ regularSpan B U, g (T.dualMap δ) = T.dualMap (h δ)

end Langlands.Stabilization.Ordinary.Local
