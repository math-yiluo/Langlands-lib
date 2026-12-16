import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPFrame
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCoherentDual
import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittIndex
import Langlands.AbelianScheme.IsogenySpecialization
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-! # The degree of an integral isogeny in dual Witt coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualDatum

/-- Determinant of the frame operator on the dual of a Witt basis for an
actual isogeny to a dual abelian scheme. -/
def FrameDegreeStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p] [PerfectRing k p]
    (P : Prerequisites.{0}) {B : AbelianScheme (Spec (CommRingCat.of k))} (Y : DualWitness B)
    (d : VirtualDieudonne.FiniteSource p k) (c : d.D.CoherentDual),
    let Δ := d.withDual c
    ∀ (i : (Y.dual P).pDivisibleGroup p ≅ (B.pDivisibleGroup p).dual Δ.exactness)
    (f : B ⟶ Y.dual P), IsIsogeny f → ∀ (z : (Y.dual P).X.left)
    {R : Type} [Fintype R] [DecidableEq R]
    (v : Module.Basis R (WittVector p k) (Δ.realization.obj (B.pDivisibleGroup p)).X),
    let op := frameOperator (P := P) (B := B) (Y := Y) (Δ := Δ) i (homToHom0 f)
    let e := (v.baseChange (FractionRing (WittVector p k))).dualBasis
    let O := Matrix.of (fun a b => e a (op (e b)))
    O.det ≠ 0 ∧ wittOrder p k O.det = (padicValNat p ((hom f).finrank z) : ℤ)

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualDatum
