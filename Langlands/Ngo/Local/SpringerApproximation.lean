import Langlands.GroupScheme.Loop.KostantSymmetry
import Langlands.GroupScheme.Loop.ExtendedAction

/-! # Uniform approximation for the affine Springer fibre with its local Picard action -/

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.Loop
open Langlands.GroupScheme.Loop.DiscScalars Langlands.Ngo.ToralTwist
universe u v w z

namespace Langlands.Ngo.Local

/-- Ngô, Proposition 3.5.1. The precision is chosen before the finite
extension and the perturbed integral parameter. -/
def SpringerApproximationStatement : Prop :=
  ∀ {k : Type u} [Field k] [Finite k] {kv : Type u} [Field kv] [Algebra k kv]
    [FiniteDimensional k kv] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} (hg : GoodCharacteristic k p.base)
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    {P : RootDatum I X Y} [P.IsReduced] {e : RootPairing.Equiv p.rootDatum P}
    {D : Type v} [Group D] {ρ : EtaleRightTorsor (Spec (CommRingCat.of (PowerSeries kv))) D}
    {a : D →* P.Aut} {A : ToralTwist (discStructure k kv) ρ a}
    {β : D →* p.basedRootDatumAut},
    (∀ d x, e.weightEquiv ((β d).val.weightEquiv x) = (a d).weightEquiv (e.weightEquiv x)) →
  ∀ {B : TwistedGroup ρ (((GroupScheme.baseChange (discStructure k kv)).mapAut G).comp
      (p.basedRootDatumAutLift.comp β))}
    {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange (discStructure k kv)).obj G)}
    {U : RelativeVector B.bundle} {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
    (K : KostantPair p e A B V W U χ ε) (x : Over.mk (𝟙 _) ⟶ A.base.bundle),
    GenericallyRegular A x →
    let q := SectionSymmetry.ofKostant K hg
    ∃ N : ℕ, 1 < N ∧ ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k']
      (d : Over.mk (discExtensionMap k kv k') ⟶ A.base.bundle),
      discReduction k kv k' N ≫ d.left =
        discReduction k kv k' N ≫ discExtensionMap k kv k' ≫ x.left →
      Nonempty (Picard.ActionIso (extendedAction q d)
        ((q.action (k := CommRingCat.of kv) x).whisker (oldTests k kv k')))

end Langlands.Ngo.Local
