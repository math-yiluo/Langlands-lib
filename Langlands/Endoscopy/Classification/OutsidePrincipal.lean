import Langlands.Endoscopy.Classification.OutsideTensor
import Langlands.Endoscopy.Classification.LateTransferValues

/-! # Principal transfer and nonempty finite packets -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open scoped Classical
set_option autoImplicit false
universe u v w i g r o a

/-- The principal general linear twist and smooth transfer from its coset. -/
def PacketTable.Transfers.PrincipalCoverage
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) : Prop :=
  Continuous (D.gl x).twist ∧ Function.Involutive (D.gl x).twist ∧
    ∀ f, ∃ k, (D.L x).matching (D.L x).principal f k

/-- The principal identity detects an occurrence. The second identity then
ensures nonvanishing on arbitrarily small levels for the shifted term. -/
def OutsidePrincipalStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K),
    D.PrincipalCoverage x → D.PointECR1 x →
    (∃ f k, (D.L x).matching (D.L x).principal f k ∧ (D.L x).extendedTheta f = 1 ∧
      B.pointDistribution (B.P x) (B.packet x) 0 k.val = 1) ∧
    Nonempty (B.packet x).Occ ∧ B.pointIndex (B.P x).group ≠ 0 ∧
    (D.PointECR2 x → ∀ (Z : (B.group x).IdentityTest → ℂ) (U : OpenSubgroup (B.group x).X),
      (∀ K' : OpenSubgroup (B.group x).X, ∀ (hc : IsCompact (K' : Set (B.group x).X))
        (hi : K' ≤ (B.group x).identity), K' ≤ U →
        let t := (B.group x).levelTest K' hc hi
        D.TransferValue x ((B.P x).family.centralRelations.mkQ (B.P x).sArthur) t (Z t)) →
      (B.group x).DetectsLevel U Z)

end Langlands.Endoscopy.Classification
