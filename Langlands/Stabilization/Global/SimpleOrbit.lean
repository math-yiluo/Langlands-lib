import Langlands.Endoscopy.Classical.TitsSplitBCAction
import Langlands.Endoscopy.Classical.TitsUnitaryAction
import Langlands.Endoscopy.Classical.TitsEvenAction

/-! # Ambient conjugacy of signed block translates -/

noncomputable section
set_option autoImplicit false
open Langlands Langlands.Endoscopy Langlands.Endoscopy.ClassicalTits
open Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.EvenOrthogonal (Cuts StandardFlag)
open Langlands.Endoscopy.EvenOrthogonal.MatrixModel.Comparison (specialEquiv)
open Langlands.Endoscopy.SplitBC (Family)
open Langlands.Endoscopy.SplitBC.LeviBlocks (leviEquiv)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints
  Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

namespace Langlands.Stabilization.Global
universe u v

/-- Relation on special orthogonal points allowing both components of the
ambient isometry group. -/
def OrthogonalOrbit {F : Type u} [Field F] [NeZero (2 : F)] {m : ℕ} {δ : Fˣ}
    (x y : EvenOrthogonal.MatrixModel.points m δ) : Prop :=
  ∃ g : Even.fullPoints m δ, g.val * x.val * g.val⁻¹ = y.val

/-- The actual Levi points of two signed block charts determine the same
ambient orbit, including the outer action for even orthogonal groups. -/
def SimpleOrbitStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p),
  (∀ (k : Family) (n : ℕ) (c d : Cuts n) (B : BlockMap c d),
    ∃ h : c.last = d.last, ∀ (x : c.Blocks F.Carrier) (y : SplitBC.points k (n-c.last) F.Carrier),
      IsConj (leviEquiv c (x,y)).val (leviEquiv d
        (B.act (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) (one_mul 1) x,
          cast (congrArg (fun i => ↥(SplitBC.points k (n-i) F.Carrier)) h) y)).val) ∧
  (∀ (E : PadicField.{v} p) [Algebra F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier] (b : Family) (n : ℕ),
    ∃ φ : ∀ c : Cuts n, Unitary.Chart F E b c, (∀ c, Unitary.Reads F E b (φ c)) ∧
      ∀ (c d : Cuts n) (B : BlockMap c d), ∃ h : c.last = d.last, ∀ x y,
        IsConj (φ c (x,y)).val (φ d
          (B.act (QuasiSplitUnitary.conjugation F E) (QuasiSplitUnitary.conjugation_sq F E) x,
            cast (congrArg (fun i => ↥(QuasiSplitUnitary.points F E b (n-i))) h) y)).val) ∧
  ∀ (m : ℕ) (δ : F.Carrierˣ),
    (∀ (K : Type v) [Field K] [CharZero K] [Algebra F.Carrier K] (r : K),
      r ^ 2 = algebraMap F.Carrier K δ →
      ∀ s t : StandardFlag m δ, s.wing = none ∨ s.cuts.last = m →
        t.wing = none ∨ t.cuts.last = m →
      ∀ es, IsEvenBlockChart F s es → ∀ et, IsEvenBlockChart F t et →
      ∀ (B : BlockMap s.cuts t.cuts) (z : ZMod 2), ∃ h : s.cuts.last = t.cuts.last,
      ∀ (x : s.cuts.Blocks F.Carrier) (y : EvenOrthogonal.special (m-s.cuts.last) δ),
        OrthogonalOrbit (es (x,specialEquiv _ δ y)).val
          (et (B.act (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) (one_mul 1) x,
            specialEquiv _ δ (cast (congrArg (fun i => ↥(EvenOrthogonal.special (m-i) δ)) h)
              (evenResidualAction z y)))).val) ∧
    ∀ (c d : Cuts m) (w w' : {w : F.Carrier // w ^ 2 = δ.val}),
      ∀ es, IsEvenWingChart F c w es → ∀ et, IsEvenWingChart F d w' et →
      ∀ (B : BlockMap c.finish d.finish) x,
        OrthogonalOrbit (es x).val
          (et (B.act (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) (one_mul 1) x)).val

end Langlands.Stabilization.Global
