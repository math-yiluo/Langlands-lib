import Langlands.Endoscopy.Classification.LeviSignedTrace
import Langlands.Endoscopy.Tempered.ResidualNaturalityStatement

/-! # Determining a Levi product identity from one GL transfer -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis MeasureTheory BaseChange
open scoped Classical
universe u v w i g r o a

namespace LeviProduct
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x} (F : R.LeviFactors p)
    (w : p.Weyl) (s : A (B.P p.residual).I) (ε : (B.group p.residual).X)

/-- The full weighted distribution, with the representative multiplied by `(1, ε)`. -/
def pairedTrace (φ : SchwartzBruhat (R.linear.Levi p)) : ℂ :=
  letI := F.countGL
  letI := F.countRes
  (↑(B.C.kind (B.P p.residual).group).index : ℂ)⁻¹ *
    ∑ j : (B.packet p.residual).Occ, B.sign p.residual j (B.P p.residual).sArthur *
      let c := (B.packet p.residual).toSupport j
      twistedDistribution ((R.linear.glGroup p).haar.prod (B.group p.residual).haar)
        (R.linear.inducing p c) (R.inducing_admissible p c) (R.shifted p w s ε c) φ

/-- A test on the full Levi in the coordinates of the shifted lift. -/
def source (f : SchwartzBruhat (R.linear.tuples p)) (h : SchwartzBruhat (B.group p.residual).X) :=
  SchwartzBruhat.tensor f (Hecke.TestFunction.leftTranslate ε⁻¹ h)

/-- The target of the GL transfer together with both residual factors. -/
abbrev Points (D : B.Transfers.{u,v,w,i,g,r,o,a}) (y : Key K) (b : A (B.P y).I)
    (H : LocalGroup.{g}) :=
  H.X × B.S.Point (D.E y b).split.pos.param.group × B.S.Point (D.E y b).split.neg.param.group

/-- The full matching relation is on test functions, independently of any
presentation of the target as a sum of tensors. Only one nonzero GL sample
is needed. The empty sum tests the complementary component. -/
structure Matching (U : R.linear.Twists p) where
  H : LocalGroup.{g}
  stable : SchwartzBruhat H.X →ₗ[ℂ] ℂ
  joint : SchwartzBruhat (R.linear.Levi p) → (Points D p.residual s H → ℂ) → Prop
  normalization : ∀ φ g (n : ℕ) (k : Fin n → (D.E p.residual s).Tests),
    joint φ (fun y => (g : SchwartzBruhat H.X) y.1 * ∑ j, B.S.tensor (k j).1 (k j).2 y.2) →
    pairedTrace F w s ε φ = stable g * ∑ j, (D.E p.residual s).value (k j)
  f : SchwartzBruhat (R.linear.tuples p)
  g : SchwartzBruhat H.X
  comparison : F.glTrace U w f = stable g
  nonzero : stable g ≠ 0
  product : ∀ h, B.S.Support (B.P p.residual) s h →
    ∃ (n : ℕ) (k : Fin n → (D.E p.residual s).Tests),
      ECR.Parabolic.MatchesSum (D.E p.residual s) h k ∧
      (n ≠ 1 → ECR.Parabolic.TensorRelation (B.packet p.residual) (D.E p.residual s) n) ∧
      joint (source (R := R) (p := p) ε f h)
        (fun y => g y.1 * ∑ j, B.S.tensor (k j).1 (k j).2 y.2)
  complementary : B.C.kind (B.P p.residual).group = .evenO →
    ∀ h : B.S.Test (B.P p.residual).group, B.S.OnComponent ((B.P p.residual).family.det s + 1) h →
      joint (source (R := R) (p := p) ε f h) 0

end LeviProduct

set_option maxHeartbeats 1600000 in
/-- The full paired trace normalization at a single nonzero GL transfer
implies the product identity at every GL test, including compatibility
with the determinant twist of the residual representations. -/
def LeviProductStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (F : R.LeviFactors p)
    (U : R.linear.Twists p), R.SignedLifts p U → D.ECR2 p.residual →
    (∀ j k, (B.packet p.residual).label j = (B.packet p.residual).label k →
      (B.packet p.residual).pairing j = (B.packet p.residual).pairing k) →
    ∀ w s ε, Tempered.ResidualComponent B p.residual s ε →
      LeviProduct.Matching F w s ε U → F.ProductIdentity U w s

end Langlands.Endoscopy.CoTempered
