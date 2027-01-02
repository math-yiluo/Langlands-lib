import Langlands.Endoscopy.CoTempered.ArthurSelectedOrbits

/-! # One regular GL comparison per repeated block -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter UntwistedGL
open scoped TensorProduct
universe u v w i g r o k n m a z d f l

set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false

namespace Presentation
variable {E : Blocks.{u,v,w}} {S T : Level.{u,v,w,i,g,r,o,m} E} {t : ℕ}
    {P : Presentation.{u,v,w,i,g,r,o,k,n,m} S T t}

/-- A single transposition in one fibre of the block map. The subgroup
comparison is at this operator alone, on every residual occurrence. -/
structure SwapComparisonAt (X : P.ArthurModels) (J : P.Merged)
    (hc : IsClosed (J.shape.parabolic E.E : Set (GeneralLinear J.rank E.E)))
    [LocallyCompactSpace (GeneralLinear J.rank E.E)]
    [NonarchimedeanGroup (GeneralLinear J.rank E.E)]
    {j k : Fin t} (h : P.block j = P.block k) where
  w : (J.model hc).Lift
  op : ParabolicModel.Operator J.levi.representation w
  regular : ArthurAction.{u,r,max u r} (GeneralLinear J.rank E.E) op.selfMap.toLinearMap
  product : LeviInsertion T.G (GeneralLinear J.rank E.E) S.G
  e : ∀ c : S.packet.Occ, letI := X.loc
    letI := X.nonarch
    S.model (S.packet.label c) ⊗[ℂ] regular.V ≃ₗ[ℂ]
      (X.act (S.packet.label c) (P.perm ⟨Equiv.swap j k, Equiv.apply_swap_eq_self h⟩)).V
  geometry : ∀ c, letI := X.loc
    letI := X.nonarch
    (X.act (S.packet.label c) (P.perm ⟨Equiv.swap j k, Equiv.apply_swap_eq_self h⟩)).CalibratedSubgroup
      regular product (e c)
  row : RowModel.{u,z,u,r} op J.shape (outsideFirst J (Equiv.swap j k))

/-- When the labels are distinct, only the factorization of the inducing
space is used. Otherwise choose one pair for each repeated label. -/
def SwapComparisons (X : P.ArthurModels) : Prop :=
  ∃ (J : P.Merged) (hc : IsClosed (J.shape.parabolic E.E : Set (GeneralLinear J.rank E.E)))
    (_ : LocallyCompactSpace (GeneralLinear J.rank E.E))
    (_ : NonarchimedeanGroup (GeneralLinear J.rank E.E)),
    (Function.Injective P.block → ∀ c : S.packet.Occ,
      Nonempty ((P.ind (S.packet.label c)).levi ≃ₗ[ℂ] J.levi ⊗[ℂ] S.model (S.packet.label c))) ∧
    ∀ b, (∃ j k, j ≠ k ∧ P.block j = b ∧ P.block k = b) →
      ∃ j k, j ≠ k ∧ P.block j = b ∧ ∃ h : P.block j = P.block k,
        Nonempty (SwapComparisonAt.{u,v,w,i,g,r,o,k,n,m,z} X J hc h)

end Presentation
open PacketCoordinates

/-- On the selected packet stages, one transposition for each repeated
label supplies the permutation part of maximal reduction. -/
def ArthurBlockSwapsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {A : PacketCoordinates B} {R : D.Operators} {G : Index (Quadratic W)}
    {Y : A.Charts R G} (C : Selection Y) (Z : ChartLines.{u,v,w,i,g,r,o,a,d,f,l} R G),
    (∀ {L M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ} {x : Key K}
      (p : B.Presentation x) (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M (t+2))
      (X : P.ArthurModels), ChosenModel C Z x p P X →
      Presentation.SwapComparisons.{u,v,w,i,g,r,o,o,i,max g (r+1),z} X) →
    ChosenPermutations C

end Langlands.Endoscopy.CoTempered
