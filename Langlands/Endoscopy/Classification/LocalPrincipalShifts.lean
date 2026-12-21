import Langlands.Endoscopy.Classification.LocalPrincipalCosets

/-! # Small central shifts of principal Levi rows -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open SimultaneousTransfer BaseChange
universe u v w i g r o a b d

namespace PrincipalCuts
variable {M : LocalGroup.{b}} {N : LocalGroup.{g}} {τ : MulAut M.X}

/-- A central translate with unchanged discriminant, subgroup measure and
quotient measure. The two centralizers are equal as subgroups of `M.X`. -/
def Orbit.Shift (z : Subgroup.center M.X) (x y : Orbit M τ) : Prop :=
  y.point = z.val * x.point ∧ y.discriminant = x.discriminant ∧
    HEq y.measure x.measure

/-- All representatives are shifted simultaneously on each side of the row.
Absolute factors agree under the source bijection. -/
def Row.Shift (z : Subgroup.center M.X) (w : Subgroup.center N.X) (R S : Row M N τ) : Prop :=
  ∃ (e : R.source ≃ S.source) (f : R.target ≃ S.target),
    (∀ x, Orbit.Shift z x.val (e x).val ∧ R.factor x.val = S.factor (e x).val) ∧
    (∀ y, Orbit.Shift w y.val (f y).val)

/-- Allow rows that can be moved into the given set at every pair of levels. -/
def Row.enlarge (rows : Set (Row M N τ)) : Set (Row M N τ) :=
  {R | ∀ (U : OpenSubgroup M.X) (V : OpenSubgroup N.X),
    ∃ (z : Subgroup.center M.X) (w : Subgroup.center N.X),
      z.val ∈ U ∧ w.val ∈ V ∧ ∃ S ∈ rows, Row.Shift z w R S}
end PrincipalCuts

namespace PacketTable.GLComparison
open PrincipalCuts

/-- Change only the Levi rows, keeping the ambient matching and all charts. -/
def PrincipalData.enlarge
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    (A : Y.PrincipalData) : Y.PrincipalData :=
  { A with levis := fun s hs t => Row.enlarge (A.levis s hs t) }

/-- Coset descent can use the enlarged Levi loci even when the induction
argument only uses Levi rows regular in the ambient groups. -/
def PrincipalShiftsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    (A : Y.PrincipalData), A.enlarge.CosetDescent → A.CosetDescent

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
