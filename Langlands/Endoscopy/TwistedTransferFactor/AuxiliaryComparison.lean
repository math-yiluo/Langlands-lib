import Langlands.Endoscopy.TwistedTransferFactor.Intermediary
import Langlands.Endoscopy.TwistedTransferFactor.LiftRatio
import Langlands.Endoscopy.TwistedTransferFactor.DualDescent
import Langlands.Endoscopy.TwistedTransferFactor.ZPairMatrix

/-! # The comparison cocycle attached to two sections and a z-pair -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Parameter Generic Data Langlands.GroupScheme ZPair Intermediary
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "T[" Y "]" => (Multiplicative Y →* ℂˣ)

/-- A continuous section whose action on the larger torus extends the prescribed
Weil action on the smaller one. -/
structure DualSection {W Y A : Type u} [Group W] [TopologicalSpace W] [AddCommGroup Y]
    [Group A] [TopologicalSpace A] (α : W →* MulAut T[Y]) (π : A →* W) (i : T[Y] →* A)
    (B : Type u) [CommGroup B] [TopologicalSpace B] [MulDistribMulAction W B] where
  R : RatioTorus π i B
  g : W →* A
  embedding : IsEmbedding R.k
  continuous : Continuous g
  section_over : ∀ w, π (g w) = w
  act : R.Acts g (MulDistribMulAction.toMulAut W B)
  compatible : ∀ w t, w • R.ι t = R.ι (α w t)

namespace DualSection

variable {W Y A A' B C : Type u} [Group W] [TopologicalSpace W] [AddCommGroup Y]
  [Group A] [TopologicalSpace A] [Group A'] [TopologicalSpace A']
  [CommGroup B] [TopologicalSpace B] [MulDistribMulAction W B]
  [CommGroup C] [TopologicalSpace C] [MulDistribMulAction W C]
  {α : W →* MulAut T[Y]} {π : A →* W} {π' : A' →* W} {i : T[Y] →* A} {j : T[Y] →* A'}

/-- The quotient data obtained from the two torus maps underlying the sections. -/
def pullback (S : DualSection α π i B) (V : DualSection α π' j C) : DualPullback W T[Y] B C where
  i := S.R.ι
  j := V.R.ι
  stable w t := ⟨α w t, (S.compatible w t).symm, (V.compatible w t).symm⟩

end DualSection

/-- The comparison uses the z-pair map in the auxiliary group and the given
inclusion of the endoscopic extension in the ambient group. -/
def AuxiliaryComparisonStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [T2Space W] [BaireSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    [SigmaCompactSpace D.group] {J : MatrixLGroup W} {F K : Type u} [Field F] [Field K]
    [Algebra F K] {H : GroupScheme (Spec (CommRingCat.of F))} {z : ZExtension H}
    {d : DualRealization D K z J} (f : ZPair.Hom d) {Y : Type u} [AddCommGroup Y]
    (i : T[Y] →* D.group) (α : W →* MulAut T[Y]),
    (∀ t, Continuous fun w => i (α w t)) → (∀ t, source D (i t) = 1) →
    (∀ x, source D x = 1 → (∀ t, x * i t = i t * x) → x ∈ i.range) →
    Realizable (source D) i α →
    ∀ {B C : Type u} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
      [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C]
      [MulDistribMulAction W B] [MulDistribMulAction W C]
      (S : DualSection α (target J) (f.ξ.comp i) B)
      (V : DualSection α (target L.toMatrixLGroup) ((Subgroup.inclusion D.le).comp i) C),
      let U := subgroup (source D) i α
      let p := proj (source D) i α
      let P := S.pullback V
      ∃ r s, S.R.LiftRatio p S.g (f.ξ.comp U.subtype) r ∧
        V.R.LiftRatio p V.g ((Subgroup.inclusion D.le).comp U.subtype) s ∧
        (∃! b, P.IsParameter p r s b) ∧ ∀ b, P.IsParameter p r s b →
          Continuous b ∧ ∀ w v, b (w * v) = b w * P.quotient.action w (b v)

end Langlands.Endoscopy.TwistedTransferFactor
