import Langlands.Ngo.ToralTwistWeyl
import Langlands.Ngo.Local.DiscCoverApproximation

/-! # Equivariant approximation of cameral covers on a disc -/

set_option autoImplicit false

universe u v w z

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.AlgebraicGeometry
open scoped MonoidalCategory

noncomputable section

namespace Langlands.Ngo.Local

attribute [local instance] Over.cartesianMonoidalCategory

/-- Structure morphism of the disc with residue field `kv`. -/
def discStructure (k kv : Type u) [Field k] [Field kv] [Algebra k kv] :
    Spec (CommRingCat.of (PowerSeries kv)) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (PowerSeries kv)))

/-- The generic point of the power series disc. -/
def discGenericPoint (kv : Type u) [Field kv] :
    Spec (CommRingCat.of (LaurentSeries kv)) ⟶ Spec (CommRingCat.of (PowerSeries kv)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries kv) (LaurentSeries kv)))

/-- The section has unit discriminant at the generic point of the disc. -/
def GenericallyRegular {k kv : Type u} [Field k] [Field kv] [Algebra k kv]
    {X : Type u} [AddCommGroup X] {ι : Type w} [Finite ι] {Y : Type z} [AddCommGroup Y]
    {P : RootDatum ι X Y} {D : Type v} [Group D]
    {ρ : EtaleRightTorsor (Spec (CommRingCat.of (PowerSeries kv))) D} {α : D →* P.Aut}
    (A : ToralTwist (discStructure k kv) ρ α)
    (a : Over.mk (𝟙 _) ⟶ A.base.bundle) : Prop :=
  ∃ u : Spec (CommRingCat.of (LaurentSeries kv)) ⟶ A.regular,
    u ≫ A.regular.ι = discGenericPoint kv ≫ a.left

/-- On points over the disc the underlying fibre operation applies the twisted
Weyl action to the Cartan coordinate. -/
lemma cameralAction_snd {k kv : Type u} [Field k] [Field kv] [Algebra k kv]
    {X : Type u} [AddCommGroup X] {ι : Type w} [Finite ι] {Y : Type z} [AddCommGroup Y]
    {P : RootDatum ι X Y} {D : Type v} [Group D]
    {ρ : EtaleRightTorsor (Spec (CommRingCat.of (PowerSeries kv))) D} {α : D →* P.Aut}
    {A : ToralTwist (discStructure k kv) ρ α} (W : A.Weyl)
    {B : Scheme.{u}} {a : B ⟶ A.base.bundle.left} {Z : Over (Spec (CommRingCat.of (PowerSeries kv)))}
    (g : Z ⟶ W.group.X) (x : Z.left ⟶ pullback a A.cover.left)
    (h : g.left ≫ W.group.X.hom =
      (x ≫ pullback.snd a A.cover.left) ≫ A.cover.left ≫ A.base.bundle.hom) :
    actOnFiber (overFiberOperation A.cover W.action.hom)
      (overFiberOperation_preserves A.cover _ W.invariant) g.left x h ≫ pullback.snd _ _ =
      (W.action.act g (Over.homMk (x ≫ pullback.snd a A.cover.left)
        (by rw [← Over.w A.cover, ← h, Over.w]))).left := by
  unfold actOnFiber overFiberOperation
  rw [pullback.lift_snd, ← Category.assoc]
  change _ = pullback.lift g.left (x ≫ pullback.snd a A.cover.left)
    (by rw [← Over.w A.cover, h]) ≫ W.action.hom.left
  congr 1
  apply pullback.hom_ext <;> simp

/-- Ngô, Lemma 3.5.2. The same precision works over every finite extension of
the ground field, with equivariance for the twisted Weyl group. -/
def CameralApproximationStatement : Prop :=
  ∀ (k kv : Type u) [Field k] [Finite k] [Field kv] [Algebra k kv] [FiniteDimensional k kv]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    {ι : Type w} [Finite ι] {Y : Type z} [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base), GoodCharacteristic k b →
    ∀ {D : Type v} [Group D] (ρ : EtaleRightTorsor (Spec (CommRingCat.of (PowerSeries kv))) D)
    (α : D →* P.Aut) (A : ToralTwist (discStructure k kv) ρ α)
    (W : A.Weyl) (a : Over.mk (𝟙 _) ⟶ A.base.bundle), GenericallyRegular A a →
    DiscCoverApproximation k kv (overFiberOperation A.cover W.action.hom)
      (overFiberOperation_preserves A.cover W.action.hom W.invariant) a.left

end Langlands.Ngo.Local
