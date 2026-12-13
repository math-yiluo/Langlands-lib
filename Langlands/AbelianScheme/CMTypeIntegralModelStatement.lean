import Langlands.AbelianScheme.LieOrderBaseChange
import Langlands.Shimura.Unitary.HarrisCMTypePrimes
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Integral CM models and Lie ranks on the special fibre -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField IsLocalRing

namespace Langlands.AbelianScheme

/-- An integral model with full ring of integers action. For each idempotent
modulo `p` the rank on the special Lie algebra counts the selected embeddings
on whose residue field the idempotent is one. -/
def CMTypeIntegralModelStatement : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsCMField L]
    (p : ℕ) [Fact p.Prime] (θ : ℂ ≃+* PadicAlgCl p) (Φ : Global.CMType L),
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (_ : CharZero R) (_ : Finite (ResidueField R)) (_ : CharP (ResidueField R) p)
      (g : ℕ) (B : AbelianScheme (Spec (.of R))) (ι : 𝓞 L →+* End B),
      2 * g = Module.finrank ℚ L ∧ B.HasRelativeDimension g ∧
      let s := Spec.map (CommRingCat.ofHom (residue R))
      let A := (baseChange s).obj B
      let α := baseChangeOrderAction s B ι
      ∀ x : 𝓞 L, (p : 𝓞 L) ∣ x ^ 2 - x →
        Module.finrank Γ(Spec (.of (ResidueField R)), ⊤)
          (LinearMap.range (lieSectionOrderAction A α (Over.mk (𝟙 ⊤)) x)) =
        Nat.card {σ : L →+* ℂ // σ ∈ Φ ∧
          x - 1 ∈ (Shimura.harrisPrime p θ.toRingHom σ).asIdeal}

end Langlands.AbelianScheme
