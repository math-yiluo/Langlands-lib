import Langlands.GroupScheme.Loop.CameralAdicMap
import Langlands.GroupScheme.Loop.CameralAdicTransport
import Langlands.GroupScheme.Loop.DiscOpen

/-! # Uniform Lie transport on discs with extended constants -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Cameral Langlands.Ngo.Local
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u v w z

namespace Langlands.GroupScheme.Loop.CameralFrameMap

open Langlands.GroupScheme.Lie ToralTwist

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
  {kv : Type u} [Field kv] [Algebra k kv] {D : Type v} [Group D]
  {ρ : EtaleRightTorsor (Spec (CommRingCat.of (PowerSeries kv))) D} {a : D →* P.Aut} {A : ToralTwist (discStructure k kv) ρ a}
  {β : D →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange (discStructure k kv)).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange (discStructure k kv)).obj G)}
  {U : RelativeVector B.bundle}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  {K : KostantPair p e A B V W U χ ε}
  {E : Evaluation A K.centralizer}

variable [Finite k] [FiniteDimensional k kv]
  [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y] [P.IsReduced]
  [IsAffineHom B.bundle.X.hom]

/-- The integral conjugator and tangent witness on the extended disc, with
identity reduction and regularity of both parameters off the special fibre. -/
structure DiscTransport {k' : Type u} [Field k'] [Algebra k k']
    (K : KostantPair p e A B V W U χ ε)
    (c d : Over.mk (discExtensionMap k kv k') ⟶ A.base.bundle) extends
    LieTransport U.adjointAction K.pair.sectionMap (chart U) c d where
  reduction : discReduction k kv k' 1 ≫ conjugator.left = discReduction k kv k' 1 ≫
    (1 : Over.mk (discExtensionMap k kv k') ⟶ B.bundle.X).left
  regular_left : DiscOpen.punctured k kv k' ≤ c.left ⁻¹ᵁ A.regular
  regular_right : DiscOpen.punctured k kv k' ≤ d.left ⁻¹ᵁ A.regular

/-- One approximation order simultaneously controls all finite constant extensions. -/
theorem uniform_lieTransport (b : P.Base) (hb : GoodCharacteristic k b) (ω : A.Weyl)
    (hn : K.IsCameralEvaluation E) (hE : E.IsRoot) (hg : GoodCharacteristic k p.base)
    (x : Over.mk (𝟙 _) ⟶ A.base.bundle) (hx : GenericallyRegular A x) :
    ∃ N : ℕ, 1 < N ∧ ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k']
      (c d : Over.mk (discExtensionMap k kv k') ⟶ A.base.bundle),
      c.left = discExtensionMap k kv k' ≫ x.left →
      discReduction k kv k' N ≫ d.left = discReduction k kv k' N ≫ c.left →
      Nonempty (DiscTransport K c d) := by
  have := A.affineBase
  have : IsAffine A.base.bundle.left := isAffine_of_isAffineHom A.base.bundle.hom
  have : Surjective A.cover.left := (toralTwistCover k P b hb (discStructure k kv) ρ a A).2.2.1
  obtain ⟨m, hm, hf⟩ := uniform b hb ω x hx
  obtain ⟨u, hu⟩ := hx
  obtain ⟨n, ho⟩ := DiscOpen.uniform k x.left A.regular (by
    rw [← hu]
    exact ⟨Classical.arbitrary _, (u _).property⟩)
  refine ⟨max m n, hm.trans_le (le_max_left _ _), ?_⟩
  intro k' _ _ _ c d hc hd
  obtain ⟨h, F, hs, hi⟩ := hf k' c d hc (discReduction_eq_of_le (le_max_left m n) hd)
  have hr := ho k' c.left (by rw [hc])
  have hr' := ho k' d.left ((discReduction_eq_of_le (le_max_right m n) hd).trans
    (by rw [hc]))
  have hden : Dense {z : (Over.mk (discExtensionMap k kv k')).left |
      c.left z ∈ A.regular ∧ d.left z ∈ A.regular} :=
    (DiscOpen.dense k kv k').mono fun _ hz => ⟨hr hz, hr' hz⟩
  have := DiscOpen.reduced k kv k'
  let J := DiscOpen.specialIdeal k kv k' ^ 1
  have : IsAdicComplete J (DiscExtension k kv k') := by
    unfold J
    rw [pow_one]
    exact DiscOpen.complete k kv k'
  have h₀ : special (discExtensionMap k kv k') J ≫ d = special (discExtensionMap k kv k') J ≫ c :=
    Over.OverMorphism.ext h
  obtain ⟨t, ht⟩ := F.exists_lieTransport J hn hE hg hden hs h₀
    (hi _ h₀ (discReduction_factorsModPow k kv k' 0))
  exact ⟨⟨t, ht, hr, hr'⟩⟩

end Langlands.GroupScheme.Loop.CameralFrameMap
