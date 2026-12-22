import Langlands.Endoscopy.CoTempered.SignedGLTest
import Langlands.Endoscopy.CoTempered.LeviProduct
import Langlands.Endoscopy.Tempered.CycleFactorTransferStatement

/-! # Transfer from the signed cycles and the residual group -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis BaseChange Tempered MeasureTheory
open scoped Classical
universe u v w i g r o a d b

namespace LeviCycles
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x} {L : B.GeneralLinear}

/-- The twist remaining at the last output of a cycle. -/
def wrap (U : L.Twists p) (b : B.C.Block) (e : ZMod 2) : L.points b →* L.points b :=
  if e = 0 then MonoidHom.id _ else (U.θ b).toMonoidHom

/-- A single-factor spectral value used in the orbital transfer on a cycle. -/
def single (U : L.Twists p) (b : B.C.Block) (e : ZMod 2)
    (f : SchwartzBruhat (L.points b)) (z : ℂ) : Prop :=
  twistedDistribution (L.group (B.C.dim b)).haar (L.factor b).representation (L.rep b).property
    (if e = 0 then 1 else (U.T b).toLinearMap) f = z

/-- Orbital data for the GL cycles. The single-group transfer is for the
actual label, representation, Haar measure and total flip of each cycle. -/
structure Blocks (U : L.Twists p) (w : p.Weyl) where
  C : CycleCoordinates (Fin p.t)
  step : ∀ j k, w.perm.symm (C.pos ⟨j,k⟩) = C.pos ⟨j,finRotate (C.m j + 1) k⟩
  label : ∀ j k, p.gl (C.pos ⟨j,k⟩) = p.gl (C.pos ⟨j,0⟩)
  parity : ∀ j, C.sign j = ∑ k, w.flip (C.pos ⟨j,k⟩)
  X : Fin C.n → LocalGroup.{g}
  Y : Fin C.n → LocalGroup.{g}
  [countX : ∀ j, SecondCountableTopology (X j).X]
  [countY : ∀ j, SecondCountableTopology (Y j).X]
  Γ : Fin C.n → Type b
  η : ∀ j, (X j).X →* (X j).X
  cont : ∀ j, Continuous (η j)
  O : LeviOrbitFamily.{0,g,d,b} Γ (fun j => (X j).haar) η
  E : LeviOrbitFamily.{0,g,d,b} Γ (fun j => (Y j).haar) (fun j => MonoidHom.id (Y j).X)
  α : ∀ j, (X j).X ≃ₜ* (Fin (C.m j + 1) → L.points (p.gl (C.pos ⟨j,0⟩)))
  S : ∀ j, Distribution (Y j).X
  transfer : ∀ j, let c := p.gl (C.pos ⟨j,0⟩)
    Continuous (wrap U c (C.sign j)) ∧
    HasSingleTransfer O E j (L.group (B.C.dim c)).haar (wrap U c (C.sign j))
      (C.m j) (α j) (single U c (C.sign j)) (S j)
  H : LocalGroup.{g}
  β : H.X ≃ₜ* (∀ j, (Y j).X)
  stable : Distribution H.X
  stable_tensor : ∀ f, stable (Hecke.TestFunction.pullback β.toHomeomorph
    (SchwartzBruhat.piTensor f)) = ∏ j, S j (f j)

attribute [instance] Blocks.countX Blocks.countY

namespace Blocks
variable {U : L.Twists p} {w : p.Weyl} (T : Blocks.{u,v,w,i,g,r,o,d,b} U w)

def cycleTest (f : SignedGLTest.Tests L) (j : Fin T.C.n) : SchwartzBruhat (T.X j).X :=
  Hecke.TestFunction.pullback (T.α j).toHomeomorph (SchwartzBruhat.piTensor
    (fun _ : Fin (T.C.m j + 1) => f (p.gl (T.C.pos ⟨j,0⟩))))

def targetTest (f : ∀ j, SchwartzBruhat (T.Y j).X) : SchwartzBruhat T.H.X :=
  Hecke.TestFunction.pullback T.β.toHomeomorph (SchwartzBruhat.piTensor f)

end Blocks

abbrev Pair (D : B.Transfers.{u,v,w,i,g,r,o,a}) (y : Key K) (s : A (B.P y).I) :=
  (B.Y.group (D.E y s).split.pos.param.group).X × (B.Y.group (D.E y s).split.neg.param.group).X

def sumTest (D : B.Transfers.{u,v,w,i,g,r,o,a}) (y : Key K) (s : A (B.P y).I) {n : ℕ}
    (k : Fin n → (D.E y s).Tests) : SchwartzBruhat (Pair D y s) :=
  ∑ j, SchwartzBruhat.tensor (k j).1.val (k j).2.val

/-- Residual orbital comparison at the chosen representative. Only the
residual match needs to be given as a sum of connected tensor tests. -/
structure Residual (D : B.Transfers.{u,v,w,i,g,r,o,a}) (y : Key K) (s : A (B.P y).I) where
  Δ : Type b
  left : Δ → Distribution (B.group y).X
  right : Δ → Distribution (Pair D y s)
  component : B.C.kind (B.P y).group = .evenO →
    ∀ δ h k, (∀ a, B.S.component (B.P y).group a = (B.P y).family.det s →
      (h : SchwartzBruhat (B.group y).X) a = (k : SchwartzBruhat (B.group y).X) a) →
      left δ h = left δ k
  transfer : ∀ h, B.S.Support (B.P y) s h → ∃ (n : ℕ) (k : Fin n → (D.E y s).Tests),
    ECR.Parabolic.MatchesSum (D.E y s) h k ∧
    (n ≠ 1 → ECR.Parabolic.TensorRelation (B.packet y) (D.E y s) n) ∧
    ∀ δ, left δ h = right δ (sumTest D y s k)

set_option maxHeartbeats 2000000 in
/-- Both full orbital distributions use the same linear combination of
products. Their equality tests the full paired normalization. -/
structure Formula (F : R.LeviFactors p) (U : R.linear.Twists p) (w : p.Weyl)
    (s : A (B.P p.residual).I) (ε : (B.group p.residual).X) where
  T : Blocks.{u,v,w,i,g,r,o,d,b} U w
  P : Residual.{u,v,w,i,g,r,o,a,b} D p.residual s
  Ξ : Type b
  Λ : Ξ → (((∀ j, T.Γ j) × P.Δ) → ℂ) →ₗ[ℂ] ℂ
  left : Ξ → Distribution (R.linear.Levi p)
  right : Ξ → Distribution (T.H.X × Pair D p.residual s)
  source : ∀ ξ (f : SignedGLTest.Tests R.linear),
    (∀ j y, f (p.gl j) (U.θ (p.gl j) y) = f (p.gl j) y) →
    ∀ h, left ξ (LeviProduct.source (R := R) (p := p) ε (SignedGLTest.tensor p f) h) =
      Λ ξ (fun q => T.O.productSum q.1 (SchwartzBruhat.piTensor (T.cycleTest f)) * P.left q.2 h)
  target : ∀ ξ y k, right ξ (SchwartzBruhat.tensor (T.targetTest y) k) =
    Λ ξ (fun q => T.E.productSum q.1 (SchwartzBruhat.piTensor y) * P.right q.2 k)
  normalization : ∀ φ g (n : ℕ) (k : Fin n → (D.E p.residual s).Tests),
    (∀ ξ, left ξ φ = right ξ (SchwartzBruhat.tensor g (sumTest D p.residual s k))) →
    LeviProduct.pairedTrace F w s ε φ = T.stable g * ∑ j, (D.E p.residual s).value (k j)

end LeviCycles

set_option maxHeartbeats 2000000 in
/-- The single-block and residual comparisons, product orbital formulas
and full paired normalization imply the Levi product identity. -/
def LeviCyclesStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x} (F : R.LeviFactors p)
    (U : R.linear.Twists p), R.SignedLifts p U → (∀ j, Function.Involutive (U.θ (p.gl j))) →
    D.ECR2 p.residual →
    (∀ j k, (B.packet p.residual).label j = (B.packet p.residual).label k →
      (B.packet p.residual).pairing j = (B.packet p.residual).pairing k) →
    ∀ w s ε, ResidualComponent B p.residual s ε →
      LeviCycles.Formula.{u,v,w,i,g,r,o,a,d,b} F U w s ε → F.ProductIdentity U w s

end Langlands.Endoscopy.CoTempered
