import Langlands.Endoscopy.CoTempered.StarPairMultiplicity
import Langlands.Endoscopy.CoTempered.StarInducedColumns

/-! # Comparison of induction in the packet and Jacquet models -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
universe t v k i g r o a w u

namespace StarPairColumn

/-- Equivalence of two actions along the specified maps. -/
def Along {P G H X Y : Type*} [Group G] [Group H]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (σ : Representation ℂ G X) (τ : Representation ℂ H Y) (f : P → G) (h : P → H) : Prop :=
  ∃ T : X ≃ₗ[ℂ] Y, ∀ z x, T (σ (f z) x) = τ (h z) (T x)

/-- One inner change of parabolic coordinates identifying the half modulus,
residual projection and GL action, independently of the residual input. -/
def Models {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B} (O : J.Operators)
    {x : Key K} (p : B.Presentation x) {E : Type u} [Field E] [TopologicalSpace E]
    {n : ℕ} (L : TableLevi B E (B.P x).group (B.P p.residual).group n)
    (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)) : Prop :=
  letI := LocalGroup.isNonarchimedean (B.group x)
  ∃ (a : (B.group x).X) (e : (O.model p).P ≃* L.P),
    (∀ z : (O.model p).P, (e z : (B.group x).X) = a * z * a⁻¹) ∧
    (∀ z, (O.model p).half.toMonoidHom z =
      (inductionCharacter L.U L.P L.closed L.decomp.le_normalizer).toMonoidHom (e z)) ∧
    (∀ z, ((O.model p).project z).2 = (L.equiv (L.decomp.projection (e z))).2) ∧
    Along (FiniteTensor.external fun j =>
      ((O.linear.group (B.C.dim (p.gl j))).model (O.linear.rep (p.gl j))).representation)
      S.representation (fun z => ((O.model p).project z).1)
        (fun z => (L.equiv (L.decomp.projection (e z))).1)

end StarPairColumn

/-- The canonical induction operator counts the induction used in a
presentation when the inducing models agree up to inner conjugation. -/
def StarPresentationCountsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B} (O : J.Operators)
    {x : Key K} (p : B.Presentation x) {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} (D : TableJacquetData B E W) {n : ℕ}
    (L : TableLevi B E (B.P x).group (B.P p.residual).group n)
    (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)) (A : Module.End ℕ (TableIrr B →₀ ℕ)),
    D.levi (B.P x).group n (B.P p.residual).group = some L →
    StarPairColumn.Models O p L S → D.InducedColumns S A → StarPairColumn.Multiplicities O A p

end Langlands.Endoscopy.CoTempered
