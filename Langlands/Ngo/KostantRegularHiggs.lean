import Langlands.Ngo.KostantSquareRoot
import Langlands.Ngo.TwistedRegularOrbit
import Langlands.Ngo.LieLocusDilationReduction
import Langlands.GroupScheme.RelativeLevi.MultiplicationDescent
import Langlands.GroupScheme.SmoothProducts

/-! # Regularity of the square root construction on pinned forms -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u v w z

namespace Langlands.Ngo

variable {S : Scheme.{u}} {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}

/-- Opens can be compared on tests admitting a frame of the outer torsor. -/
theorem EtaleRightTorsor.opens_ext_in_frames (ρ : EtaleRightTorsor S D)
    {Z : Over S} {O P : Z.left.Opens}
    (h : ∀ {T : Over S} (i : T ⟶ Z), ρ.F.obj (op T) → i.left ⁻¹ᵁ O = i.left ⁻¹ᵁ P) :
    O = P := by
  obtain ⟨𝒰, h𝒰⟩ := (ρ.pullback Z.hom).locally_nonempty
  apply SetLike.ext
  intro z
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq z
  let j : Over.mk (𝒰.f i ≫ Z.hom) ⟶ Z := Over.homMk (𝒰.f i) rfl
  exact SetLike.ext_iff.mp (h j (h𝒰 i).some) y

namespace Hitchin

/-- A dilation-stable invariant open remains invariant on the line twist. -/
theorem Dilation.Commutes.stableOpen {G : GroupScheme S} {V : Over S} {F : LineBundle S}
    {α : SchemeAction G V} {δ : Dilation V} (hc : δ.Commutes α)
    (M : LineTwist δ F) {O : V.left.Opens} (hd : δ.Stable O) (ha : α.IsInvariantOpen O) :
    letI := Dilation.Commutes.action hc M
    HiggsPair.StableOpen G (M.twistOpen O) := by
  suffices h : ∀ {Z : Over S} (g : Z ⟶ G.X) (x : Z ⟶ M.bundle),
      ((hc.action M).act g x).left ⁻¹ᵁ M.twistOpen O = x.left ⁻¹ᵁ M.twistOpen O by
    have h' := h (fst G.X M.bundle) (snd G.X M.bundle)
    rw [SchemeAction.act, lift_fst_snd, Category.id_comp] at h'
    exact h'
  intro Z g x
  apply SetLike.ext
  intro z
  obtain ⟨T, i, _, ⟨e⟩, y, rfl⟩ := exists_framed_neighborhood F Z z
  change y ∈ (i ≫ (hc.action M).act g x).left ⁻¹ᵁ M.twistOpen O ↔
    y ∈ (i ≫ x).left ⁻¹ᵁ M.twistOpen O
  rw [SchemeAction.naturality, M.preimage_twistOpen hd e, M.preimage_twistOpen hd e,
    hc.action_chart]
  exact ha.mem_act_iff _ _ y

end Hitchin

namespace ToralTwist.KostantPair

open Hitchin

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
  {f : S ⟶ Spec (CommRingCat.of k)} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {β : D →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum} {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)
  (hg : GoodCharacteristic k p.base) (ho : TwistedRegularOrbitStatement.{u,v,w,z})
  {δ : ToralDilation k P} (E : A.Dilation δ) (L : B.LieDilation V W U)

include hg ho

/-- The frame comparison with the split regular locus transports scalar invariance. -/
theorem regular_stable : (Hitchin.Dilation.ofGm L.action).Stable K.regular := by
  intro T r x
  rw [Hitchin.Dilation.ofGm_act]
  apply ρ.opens_ext_in_frames (Z := T)
  intro R i s
  change (i ≫ L.action.act _ x).left ⁻¹ᵁ K.regular = (i ≫ x).left ⁻¹ᵁ K.regular
  obtain ⟨y, hy⟩ := (B.splitLieFrame V W U s).surjective (i ≫ x)
  rw [SchemeAction.naturality, ← hy, L.frame, (ho hg K).2.2 s, (ho hg K).2.2 s]
  have ht := (lieLocusDilation k G p hg (adjointAction G) (vectorActions G).adjoint_spec).2.2.1
  exact SetLike.ext (ht.mem_act_iff (splitScalar f R (i ≫ (Gm.pointsEquiv S T).symm r)) y)

/-- The adjoint action also preserves the regular open on the outer form. -/
theorem regular_invariant : U.adjointAction.IsInvariantOpen K.regular := by
  apply ρ.opens_ext_in_frames (Z := B.bundle.X ⊗ U.X)
  intro R i s
  let g := i ≫ fst B.bundle.X U.X
  let x := i ≫ snd B.bundle.X U.X
  have hi : U.adjointAction.act g x = i ≫ U.adjointAction.hom := by
    rw [SchemeAction.act, ← comp_lift, lift_fst_snd, Category.comp_id]
  change (i ≫ U.adjointAction.hom).left ⁻¹ᵁ K.regular = x.left ⁻¹ᵁ K.regular
  obtain ⟨y, hy⟩ := (B.splitLieFrame V W U s).surjective x
  obtain ⟨h, hh⟩ := (B.splitGroupFrame s).surjective g
  rw [← hi, ← hy, ← hh, ← B.splitLieFrame_adjoint, (ho hg K).2.2 s, (ho hg K).2.2 s]
  have ht := (lieRegularStatement k G p hg (adjointAction G) (vectorActions G).adjoint_spec).2.1
  exact SetLike.ext (ht.mem_act_iff h y)

/-- The square root construction over the actual regular open of the pinned form. -/
theorem regularHiggs_of_squareRoot (hr : KostantSquareRootStatement.{u})
    {F R : LineBundle S} (θ : Scheme.Modules.tensorObj R.obj R.obj ≅ F.obj)
    (M : LineTwist (Hitchin.Dilation.ofGm L.action) F)
    (N : LineTwist (Hitchin.Dilation.ofGm E.baseAction) F)
    (b : Over.mk (𝟙 S) ⟶ N.bundle) :
    let Q := K.squareAction hg E L
    letI := Hitchin.Dilation.Commutes.action Q.commutes M
    HiggsPair.StableOpen B.bundle (M.twistOpen K.regular) ∧
      ∃ P : Q.Section M N θ b, P.pair.fieldOpen (M.twistOpen K.regular) = ⊤ := by
  let Q := K.squareAction hg E L
  have hV : (Hitchin.Dilation.ofGm L.action).Stable K.regular := K.regular_stable hg ho L
  refine ⟨Hitchin.Dilation.Commutes.stableOpen Q.commutes M hV (K.regular_invariant hg ho), ?_⟩
  have : Smooth B.bundle.X.hom := by
    obtain ⟨𝒰, h𝒰⟩ := ρ.locally_nonempty
    apply RelativeLevi.smooth_of_etaleCover 𝒰
    intro i
    let : Smooth G.X.hom := p.isConnectedReductive.smooth
    exact smooth_of_over_iso (B.space.chartIso (h𝒰 i).some).symm
      (inferInstanceAs (Smooth (Limits.pullback.snd (Limits.pullback.snd G.X.hom f) (𝒰.f i))))
  obtain ⟨P⟩ := hr Q θ M N b
  exact ⟨P, P.regular K.regular hV (ho hg K).2.1.range_section⟩

variable (hr : KostantSquareRootStatement.{u})
  {F R : LineBundle S} (θ : Scheme.Modules.tensorObj R.obj R.obj ≅ F.obj)
  (M : LineTwist (Hitchin.Dilation.ofGm L.action) F)
  (N : LineTwist (Hitchin.Dilation.ofGm E.baseAction) F)
  (b : Over.mk (𝟙 S) ⟶ N.bundle)

/-- A chosen section at the given parameter, retaining the points in all root frames. -/
def regularHiggs : (K.squareAction hg E L).Section M N θ b :=
  (K.regularHiggs_of_squareRoot hg ho E L hr θ M N b).2.choose

theorem regularHiggs_fieldOpen :
    letI := Hitchin.Dilation.Commutes.action (K.squareAction hg E L).commutes M
    (K.regularHiggs hg ho E L hr θ M N b).pair.fieldOpen (M.twistOpen K.regular) = ⊤ :=
  (K.regularHiggs_of_squareRoot hg ho E L hr θ M N b).2.choose_spec

end ToralTwist.KostantPair
end Langlands.Ngo
