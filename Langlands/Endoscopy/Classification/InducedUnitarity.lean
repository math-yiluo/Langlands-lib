import Langlands.Endoscopy.Classification.LocalSystem
import Langlands.Representation.Induction.CompactQuotientDuality

/-! # Unitarity of occurrences in a proper parabolic presentation -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory
open scoped ComplexConjugate

universe u v w i g r o a

namespace ParabolicModel

/-- Analytic normalization on the group of points. The convention for the
modular character is the one with left covariance on induced functions. -/
def Normalized {M : Type g} [Group M] [TopologicalSpace M]
    (H : LocalGroup.{g}) (P : ParabolicModel H.X M) : Prop :=
  letI : LocallyCompactSpace P.P := P.closed.locallyCompactSpace
  CompactSpace (Induction.LeftQuotient P.P) ∧
    (∀ h : H.X, Measure.modularCharacter h = 1) ∧
    ∀ q : P.P, conj (P.half.toMonoidHom q : ℂ) * (P.half.toMonoidHom q : ℂ) =
      ((Measure.modularCharacter q : ℝ) : ℂ)

end ParabolicModel

variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.GeneralLinear
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    (T : B.GeneralLinear)

/-- The GL blocks may include just one member of a non-self-dual pair. -/
def InductionPreservesForms : Prop :=
  ∀ (x y : Key K) (t : ℕ) (gl : Fin t → B.C.Block)
    (P : ParabolicModel (B.group x).X
      ((∀ j, (T.group (B.C.dim (gl j))).X) × (B.group y).X)),
    P.Normalized (B.group x) →
    (∀ j, (T.group (B.C.dim (gl j))).Unitary (T.rep (gl j))) →
    B.UnitaryMembers y → ∀ c : (B.packet y).Support,
      IsUnitarizable (P.ind (Induction.BinaryTensor.external
        (FiniteTensor.external fun j => ((T.group (B.C.dim (gl j))).model (T.rep (gl j))).representation)
        ((B.group y).model c.val).representation))

end PacketTable.GeneralLinear

namespace PacketTable.Transfers.Operators
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} (R : D.Operators)

/-- Only the GL factors actually used in this presentation. -/
def UnitaryBlocks {x : Key K} (p : B.Presentation x) : Prop :=
  ∀ j, (R.linear.group (B.C.dim (p.gl j))).Unitary (R.linear.rep (p.gl j))

end PacketTable.Transfers.Operators

/-- The tensor and induction construction, followed by descent to every
marked summand. The residual forms in the last part come from strict descent. -/
def InducedUnitarityStatement : Prop :=
  (∀ (H : LocalGroup.{g}) (M : Type g) [Group M] [TopologicalSpace M]
    (P : ParabolicModel H.X M), P.Normalized H →
    ∀ (V : Type r) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ M V),
      IsUnitarizable ρ → IsUnitarizable (P.ind ρ)) ∧
  (∀ (W : Type u) [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (T : B.GeneralLinear), T.InductionPreservesForms) ∧
  ∀ (W : Type u) [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W) G,
    (L.claims C).Below G → (L.claims C).AllParameters G →
    ∀ ψ : G.Param,
      let B := L.table G.extension
      let R := L.ops G.extension
      let x := G.key ψ
      ∀ p : B.Presentation x, 0 < p.t → (R.model p).Normalized (B.group x) →
        R.UnitaryBlocks p → (∀ c, IsUnitarizable (R.ind p c)) ∧ B.UnitaryMembers x

end Langlands.Endoscopy.Classification
