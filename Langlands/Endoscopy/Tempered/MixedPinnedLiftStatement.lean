import Langlands.Endoscopy.Classification.LocalIntertwining
import Langlands.Endoscopy.Classical.TitsSplitBCAction
import Langlands.Endoscopy.Classical.TitsUnitaryAction
import Langlands.Endoscopy.Classical.TitsEvenExtended
import Langlands.Endoscopy.Tempered.BlockRegroupingStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification ClassicalTits
open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel.Comparison (specialEquiv)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints
  Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

namespace MixedPinned

/-- Read the signed permutation of the packet slots in the order of the flag. -/
def relabel {n : ℕ} {c : Cuts n} {I : Type} {d : I → ℕ}
    (ρ : ↥c.ends ≃ I) (h : ∀ i, d (ρ i) = c.width i) (D : SignedBlocks d) : BlockMap c c where
  perm := ρ.trans (D.perm.trans ρ.symm)
  size i := by
    change c.width (ρ.symm (D.perm (ρ i))) = c.width i
    rw [← h, Equiv.apply_symm_apply, D.size, h]
  sign i := D.sign (ρ i)

/-- Read the GL matrices in the order of the flag. -/
def reorder {n : ℕ} {c : Cuts n} {I : Type} {d : I → ℕ}
    (ρ : ↥c.ends ≃ I) (h : ∀ i, d (ρ i) = c.width i) {E : Type*} [Field E]
    (x : ∀ i, GeneralLinear (d i) E) : c.Blocks E :=
  fun i => cast (congrArg (fun k => GeneralLinear k E) (h i)) (x (ρ i))

/-- A Levi section given in matrix coordinates admits a lift with prescribed
representative, trivial residual action and the signed action in the slot order. -/
def Realizes.{g} {n : ℕ} (c : Cuts n) {F E : Type*} [Field F] [Field E] [Algebra F E]
    [TopologicalSpace E] [IsTopologicalRing E] (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1)
    {H Y S : Type*} [Group H] [Group Y] (j : H →* Y) (L : c.Blocks E → S → Y)
    (W : BlockMap c c → H → Prop) : Prop :=
  ∀ {G X R : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group X] [TopologicalSpace X] [Group R] [TopologicalSpace R]
    (P : ParabolicModel G (X × R)) (γ : G ≃* H) (r : R → S)
    {I : Type} [Fintype I] (d : I → ℕ) (ρ : ↥c.ends ≃ I) (h : ∀ i, d (ρ i) = c.width i)
    (α : X ≃ₜ* (∀ i, GeneralLinear (d i) E)),
    (∀ x y, j (γ (P.lift (x, y))) = L (reorder ρ h (α x)) (r y)) →
    ∀ D : SignedBlocks d, (relabel ρ h D).parity = D.parity ∧
      ∃ (w : P.Lift) (θ : X ≃ₜ* X), W (relabel ρ h D) (γ w.rep) ∧
        (∀ m, w.act m = (θ m.1, m.2)) ∧
        ∀ x, α (θ x) = permuteBlocks d D.perm D.size D.sign
          (H := fun k => GeneralLinear k E) (fun k => glTwist σ k hσ) (α x)

end MixedPinned
open MixedPinned
universe u v g k
attribute [local instance] SplitBC.padic_charZero

/-- Pinned lifts for the classical matrix models with the residual factor fixed. -/
def MixedPinnedLiftStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p),
    (∀ (b : SplitBC.Family) (n : ℕ) (c : Cuts n),
      Realizes.{g} c (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) (one_mul 1)
        (MonoidHom.id ↥(SplitBC.points b n F.Carrier))
        (fun x y => (SplitBC.LeviBlocks.leviEquiv (b := b) c (x, y)).val)
        (fun B t => ∃ a : Signed n, BC.Corresponds B a ∧
          (BC.frame F b n).read t = matrix (BC.kind b) F.Carrier a)) ∧
    (∀ (E : PadicField.{v} p) [Algebra F.Carrier E.Carrier]
      [Algebra.IsQuadraticExtension F.Carrier E.Carrier] (b : SplitBC.Family) (n : ℕ),
      ∃ φ : ∀ c : Cuts n, Unitary.Chart F E b c, (∀ c, Unitary.Reads F E b (φ c)) ∧
        ∀ c : Cuts n, Realizes.{g} c (QuasiSplitUnitary.conjugation F E)
          (QuasiSplitUnitary.conjugation_sq F E) (MonoidHom.id ↥(QuasiSplitUnitary.points F E b n))
          (fun x y => (φ c (x, y)).val)
          (fun B t => ∃ a : Signed (SplitBC.size b n), Unitary.Corresponds b B a ∧
            (Unitary.frame F E b n).read t = matrix .linear E.Carrier a)) ∧
    ∀ (m : ℕ) (d : F.Carrierˣ),
      (∃ ε : Even.fullPoints m d, ε.val.val = Even.epsilonMatrix m ∧
        ∀ (K : Type k) [Field K] [CharZero K] [Algebra F.Carrier K] (r : K)
          (hr : r ^ 2 = algebraMap F.Carrier K d) (s : StandardFlag m d),
          s.wing = none ∨ s.cuts.last = m → ∀ e, IsEvenBlockChart F s e →
          Realizes.{g} s.cuts (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) (one_mul 1)
            (Even.fullPoints m d).subtype
            (fun x (y : ↥(EvenOrthogonal.special (m - s.cuts.last) d) × Bool) =>
              (e (x, specialEquiv _ d y.1)).val.val * (if y.2 then ε.val else 1))
            (fun B t => (t ∈ Even.special m d ↔ B.parity = 0) ∧
              ∃ a : Signed (m + 1), Even.Corresponds B 0 a ∧
                (Even.fullFrame m d r hr).read t = matrix .even K a)) ∧
      ∀ (c : Cuts m) (r : {r : F.Carrier // r ^ 2 = d.val}), c.last < m →
        ∀ e, IsEvenWingChart F c r e →
          Realizes.{g} c.finish (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) (one_mul 1)
            (Even.fullPoints m d).subtype (fun x (_ : Unit) => (e x).val.val)
            (fun B t => (t ∈ Even.special m d ↔ B.parity = 0) ∧
              ∃ a : Signed (m + 1), Even.Corresponds B 0 a ∧
                (Even.fullFrame m d r.val (by simpa using r.property)).read t =
                  matrix .even F.Carrier a)

end Langlands.Endoscopy.Tempered
