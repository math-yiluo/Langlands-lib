import Langlands.GroupScheme.Loop.CameralDiagonalization
import Langlands.Ngo.CameralRootDescent

/-! # The invariant of the transported vector on a reduced base -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Cameral
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u v w z

namespace Langlands.GroupScheme.Loop.CameralFrameMap

open Langlands.GroupScheme.Lie ToralTwist

open SectionTangent

section Tests

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
  {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {T : Over S} {c d : T ⟶ A.base.bundle}

/-- A geometric test with a chosen frame above a given parameter. -/
structure FramedTest (d : T ⟶ A.base.bundle) where
  Z : Over S
  g : Z ⟶ T
  Ω : Type u
  [field : Field Ω]
  [alg : Algebra k Ω]
  [closed : IsAlgClosed Ω]
  i : (Over.map f).obj Z ≅ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Ω))
  q : Frame A (.id ρ) (g ≫ d)

attribute [local instance] FramedTest.field FramedTest.alg FramedTest.closed

private theorem frame_over (d : T ⟶ A.base.bundle) [Surjective A.cover.left] (x : T.left) :
    ∃ (Z : Over S) (g : Z ⟶ T) (_ : Frame A (.id ρ) (g ≫ d)), x ∈ Set.range g.left := by
  obtain ⟨𝒰, h𝒰⟩ := (ρ.pullback T.hom).locally_nonempty
  have : Scheme.JointlySurjective (Scheme.precoverage @Etale.{u}) :=
    (fun Q : MorphismProperty Scheme.{u} =>
      (inferInstance : Scheme.JointlySurjective (Scheme.precoverage Q))) @Etale
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq x
  let Y := (Over.map T.hom).obj (Over.mk (𝒰.f i))
  let t : Y ⟶ T := Over.homMk (𝒰.f i) rfl
  let b := (t ≫ d).left
  let h := pullback.fst b A.cover.left
  let l := pullback.snd b A.cover.left
  obtain ⟨z, hz⟩ := Surjective.surj (f := h) y
  let Z := Over.mk (h ≫ Y.hom)
  let m : Z ⟶ Y := Over.homMk h rfl
  let n : Z ⟶ A.space.bundle := Over.homMk l (by
    rw [← Over.w A.cover, ← Category.assoc, show l ≫ A.cover.left = h ≫ b from pullback.condition.symm,
      Category.assoc, show b ≫ A.base.bundle.hom = Y.hom from Over.w (t ≫ d)]
    rfl)
  have hn : n ≫ A.cover = (m ≫ t) ≫ d := by
    rw [Category.assoc]
    exact Over.OverMorphism.ext (pullback.condition (f := b) (g := A.cover.left)).symm
  refine ⟨Z, m ≫ t, Frame.ofLift (ρ.F.map m.op (h𝒰 i).some) ⟨n, hn⟩, z, ?_⟩
  change (𝒰.f i) (h z) = x
  rw [hz, hy]

/-- Such tests lie over every point, with no choice of a splitting field fixed in advance. -/
theorem framedTest_over (d : T ⟶ A.base.bundle) [Surjective A.cover.left] (x : T.left) :
    ∃ t : FramedTest d, x ∈ Set.range t.g.left := by
  obtain ⟨Z, g, r, z, hz⟩ := frame_over d x
  obtain ⟨Ω, _, _, u, hu⟩ := RootDescent.geometric_point z
  let R := Over.mk (u ≫ Z.hom)
  let l : R ⟶ Z := Over.homMk u rfl
  let v := ((Over.map f).obj R).hom
  let : Algebra k Ω := (Spec.preimage v).hom.toAlgebra
  let i : (Over.map f).obj R ≅ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Ω)) :=
    Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (Spec.map_preimage v))
  refine ⟨⟨R, l ≫ g, Ω, i, r.restrict l (Category.assoc _ _ _).symm⟩, IsLocalRing.closedPoint Ω, ?_⟩
  change g.left (u (IsLocalRing.closedPoint Ω)) = x
  rw [hu, hz]

private theorem regular_of_mem (t : FramedTest d) {x : T.left}
    (hx : x ∈ Set.range t.g.left) (hc : c.left x ∈ A.regular) :
    (t.g ≫ c).left ⁻¹ᵁ A.regular = ⊤ := by
  obtain ⟨y, rfl⟩ := hx
  have hi : Function.Injective t.i.hom.left := (Scheme.Hom.homeomorph t.i.hom.left).injective
  apply top_unique
  intro z _
  have h : z = y := hi (Subsingleton.elim (α := PrimeSpectrum t.Ω) _ _)
  subst z
  exact hc

/-- The regular framed tests detect equality of maps to the invariant base
when both parameters are regular on a common dense set of a reduced scheme. -/
theorem ext_of_framedTests [Surjective A.cover.left] [IsReduced T.left]
    (hd : Dense {x : T.left | c.left x ∈ A.regular ∧ d.left x ∈ A.regular})
    (a b : T ⟶ A.base.bundle)
    (h : ∀ t : FramedTest d, (t.g ≫ c).left ⁻¹ᵁ A.regular = ⊤ →
      (t.g ≫ d).left ⁻¹ᵁ A.regular = ⊤ → t.g ≫ a = t.g ≫ b) : a = b := by
  have := A.affineBase
  have : IsDominant (equalizer.ι a.left b.left) := by
    refine ⟨hd.mono ?_⟩
    intro x hx
    obtain ⟨t, ht⟩ := framedTest_over d x
    have he := h t (regular_of_mem t ht hx.1) (regular_of_mem t ht hx.2)
    obtain ⟨z, hz⟩ := ht
    refine ⟨equalizer.lift t.g.left (congrArg Over.Hom.left he) z, ?_⟩
    rw [← Scheme.Hom.comp_apply, equalizer.lift_ι, hz]
  apply Over.OverMorphism.ext
  exact ext_of_isDominant_of_isSeparated A.base.bundle.hom (a.w.trans b.w.symm)
    (equalizer.ι a.left b.left) (equalizer.condition _ _)

end Tests

attribute [local instance] FramedTest.field FramedTest.alg FramedTest.closed

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {β : D →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle} {T R : Over S}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)
  {c d : T ⟶ A.base.bundle} {E : Evaluation A K.centralizer}

open CategoryTheory.CartesianMonoidalCategory

/-- Use the Lie functor represented by the twisted adjoint vector space. -/
def chart {H : GroupScheme S} (U : RelativeVector H) :
    @LieChart S H U.X U.adjointAction := by
  let : ModObj H.X U.X := U.adjointAction
  exact ⟨U.points, U.naturality, U.adjoint_spec⟩

private theorem characteristic_invariant (K : KostantPair p e A B V W U χ ε) :
    U.adjointAction.hom ≫ K.pair.characteristic = snd B.bundle.X U.X ≫ K.pair.characteristic := by
  have h := K.adjoint (fst B.bundle.X U.X) (snd B.bundle.X U.X)
  rwa [SchemeAction.act, lift_fst_snd, Category.id_comp] at h

variable {K}

set_option maxHeartbeats 3000000 in
/-- The transported Lie vector has the invariant of the original section
on the entire reduced test base. -/
theorem vector_invariant (F : CameralFrameMap d c) [Surjective A.cover.left] [IsReduced T.left]
    (hn : K.IsCameralEvaluation E) (hE : E.IsRoot) (hg : GoodCharacteristic k p.base)
    (hd : Dense {x : T.left | c.left x ∈ A.regular ∧ d.left x ∈ A.regular})
    (hs : ∀ {R} (g : R ⟶ T) (q : Frame A (.id ρ) (g ≫ d)), (F.map g rfl rfl q).s = q.s)
    (j : relativeKernel K.centralizer (Over.mk c.left))
    (hj : differential (b := U.adjointAction) K.pair.sectionMap c j = U.points T (c ≫ K.pair.sectionMap)) :
    F.vector (b := U.adjointAction) K.pair.sectionMap (chart U) hE j ≫ K.pair.characteristic = c := by
  refine F.vector_invariant_of_conjugate (G := B.bundle) (V := U.X) (b := U.adjointAction)
    (ε := K.pair.sectionMap) (E := E) (chart U) hE K.pair.characteristic
    (characteristic_invariant K) K.section_comp j hj ?_
  intro a b hab
  apply ext_of_framedTests hd a b
  intro t hc hd'
  apply hab t.g
  exact F.conjugateAt_geometric (K := K) (E := E) hn hE hg j t.g t.i hc hd' t.q (hs _ _)

end Langlands.GroupScheme.Loop.CameralFrameMap
