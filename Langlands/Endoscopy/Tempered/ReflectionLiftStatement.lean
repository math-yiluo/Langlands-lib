import Langlands.Endoscopy.Tempered.DeterminantCovarianceStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet ClassicalTits InducedLabels
open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel (points)
open scoped Classical Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v w i g r o a f l

/-- The GL labels enumerate the matrix blocks. Their coordinates carry the
pinned twists at good labels and give the prescribed Levi embedding `J`. -/
def InducedLabels.ReflectionCoordinates
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (R : D.Operators) {x : Key K} (q : B.Presentation x) (Y : R.linear.Twists q)
    {p : ℕ} [Fact p.Prime] (F : PadicField.{f} p) {k : ℕ} (c : Cuts k)
    (J : (∀ j, R.linear.points (q.gl j)) → c.Blocks F.Carrier → Prop) : Prop :=
  ∃ (β : Fin q.t ≃ ↥c.ends)
    (φ : ∀ j, GeneralLinear (c.width (β j)) F.Carrier ≃* R.linear.points (q.gl j)),
    (∀ j, c.width (β j) = B.C.dim (q.gl j)) ∧
    (∀ j, B.C.goodType (B.P x).group (q.gl j) → ∀ z,
      φ j (glTwist (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) _ (one_mul 1) z) =
        Y.θ (q.gl j) (φ j z)) ∧
    ∀ z, J (fun j => φ j (z (β j))) z

/-- Recover the simultaneous reflection chart of the actual representatives
from signed action and connected Levi coordinates in the full group. -/
def ReflectionLiftStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (R : D.Operators) {x : Key K} (q : B.Presentation x) (Y : R.linear.Twists q),
    R.SignedLifts q Y →
    ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{f} p) {m : ℕ} {d : F.Carrierˣ}
      (L : Type l) [Field L] [CharZero L] [Algebra F.Carrier L]
      (e : (B.group x).X ≃* Even.fullPoints m d),
      (∀ t, t ∈ (B.group x).identity ↔ e t ∈ Even.special m d) →
      ((∃ (b : L) (_ : b ^ 2 = algebraMap F.Carrier L d) (s : StandardFlag m d),
        (s.wing = none ∨ s.cuts.last = m) ∧ ∃ es, IsEvenBlockChart F s es ∧
          ∃ ι : points (m - s.cuts.last) d →* (B.group q.residual).X,
            ReflectionCoordinates R q Y F s.cuts fun z a => ∀ h,
              (e ((R.model q).lift (z, ι h)).val).val = (es (a, h)).val.val) ∨
       (∃ (c : Cuts m) (w : {w : F.Carrier // w ^ 2 = d.val}), ∃ es,
         IsEvenWingChart F (d := d) c w es ∧
           ReflectionCoordinates R q Y F c.finish fun z a =>
             (e ((R.model q).lift (z, 1)).val).val = (es a).val.val)) →
      ReflectionChart.{u,v,w,i,g,r,o,a,f,l} R q

end Langlands.Endoscopy.Tempered
