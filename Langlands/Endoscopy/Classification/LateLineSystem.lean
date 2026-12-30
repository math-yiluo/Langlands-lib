import Langlands.Automorphic.CuspidalSpectralDeterminantTwist
import Langlands.Endoscopy.Classification.LateProjection

/-! # The ordinary rank-one parents in a simultaneous family -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Langlands.Endoscopy.Classification
open Langlands.Global Langlands.Automorphic Parameter LocalKind PacketTable.SimpleLifts

universe i
namespace Late
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    {I : Type i} (m : I → ℕ+) (ω : I → HeckeCharacter K)

abbrev LineIndex := {j : I // (m j).val = 1}

set_option maxHeartbeats 600000 in
/-- A realization of the rank-one part of an ordinary family. The same central characters
control the actual finite local factors and the local parameters at geometric reciprocity. -/
structure OrdinaryLines (orth : I → Prop) (V : Finset (FinitePlace K)) where
  mu : LineIndex m → GlobalPacket.FixedClass (RingEquiv.refl K) 1
  distinct : Function.Injective mu
  actual : ∀ j, ∃ R : CuspidalOperatorRealization K 0,
    R.isoClass = (mu j).val ∧ R.HasCentralCharacter (ω j.val) ∧
    ∃ P : CuspidalSpectralPresentation.{0,0} R, ∀ v,
      ∃ e : P.localFactor v ≃ₗ[ℂ] ℂ, ∀ g x,
        e ((P.localFactor v).representation g x) =
          ((ω j.val).finiteLocalDeterminant 1 v g : ℂ) * e x
  p : ∀ v : FinitePlace K, ProjectionAt v
  geometric : ∀ v, GeometricAt v (p v)
  rep : ∀ v : FinitePlace K, LineIndex m → LRep nonarchimedean (Wv v) 1
  line : ∀ v j, TameFactor ⊥ (rep v j) ∧ HasParity (.untwisted _) (rep v j).val 1
  tame : ∀ v j, Tame ((ω j.val).finiteComponent v) → TameFactor (wildAt v) (rep v j)
  auxTame : ∀ v : V, ∀ j, TameFactor (wildAt v.val) (rep v.val j)
  det : ∀ v j w, Matrix.GeneralLinearGroup.det (lWeil (rep v j).val w) =
    (ω j.val).finiteComponent v ((p v).ab w)
  unique : ∀ v (j : LineIndex m) (r : LRep nonarchimedean (Wv v) 1),
    (∀ t, r.val (deligneIn nonarchimedean (Wv v) t) = 1) →
    (∀ w, Matrix.GeneralLinearGroup.det (lWeil r.val w) =
      (ω j.val).finiteComponent v ((p v).ab w)) → r = rep v j
  matching : ∀ v : V,
    ∀ F : Family (wildAt v.val) (.untwisted _) m (fun j => if orth j then 1 else -1)
      (fun j => Slots (m j)) (fun j => size (m := m j)),
    (∀ j w, F.det j w = (ω j).finiteComponent v.val ((p v.val).ab w)) →
    ∀ j : LineIndex m, ∀ a : Slots (m j.val),
      F.label ⟨j.val, a⟩ = ⟨1, lClassOf (rep v.val j)⟩

end Late

open Late in
/-- With the determinant and isolation conditions of the ordinary auxiliary construction,
all degree-one parents lift simultaneously, even in the presence of larger parents. -/
def LateLineSystemStatement : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    {E : Type} [Field E] [NumberField E] [Algebra K E]
    {I : Type i} [Fintype I] (m : I → ℕ+) (orth : I → Prop) (first : I)
    {u : FinitePlace K} {S : Finset (FinitePlace K)} {B : ℕ}
    (P : Places K E u S B I) (ω : I → HeckeCharacter K),
    (∀ j, ω j ^ 2 = 1) → (∀ v : P.V, OrdinaryAt v.val m orth first (P.other v) ω) →
    Function.Injective (fun j : LineIndex m => ω j.val) ∧ Nonempty (OrdinaryLines m ω orth P.V)

end Langlands.Endoscopy.Classification
