import Langlands.Ngo.CameralEndoscopy
import Langlands.Ngo.CameralRegularEvaluationProof
import Langlands.Ngo.ToralTransferProof

/-! # Endoscopic transfer between the cameral tori at a regular parameter -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Ngo.ToralTwist
open scoped CategoryTheory.MonObj
universe u v w z t

namespace Langlands.Ngo.Cameral

private theorem points_map {S Z : Scheme.{u}} (c : Z ⟶ S) {M N : GroupScheme S}
    (m : M ⟶ N) (T : Over Z) (y : T ⟶ ((baseChange c).obj M).X) :
    baseChangePointsEquiv c N T (y ≫ ((baseChange c).map m).hom.hom) =
      baseChangePointsEquiv c M T y ≫ m.hom.hom :=
  (Over.mapPullbackAdj c).homEquiv_naturality_right_symm y m.hom.hom

private theorem points_comp {S S' Z : Scheme.{u}} (a : S' ⟶ S) (c : Z ⟶ S')
    (M : GroupScheme S) (T : Over Z) (y : T ⟶ ((baseChange (c ≫ a)).obj M).X) :
    (baseChangePointsEquiv a M ((Over.map c).obj T)
      (baseChangePointsEquiv c ((baseChange a).obj M) T
        (y ≫ (baseChangeCompIso a c M).hom.hom.hom))).left =
      (baseChangePointsEquiv (c ≫ a) M T y).left := by
  rw [baseChangePointsEquiv_base_comp]
  have hz : (y ≫ (baseChangeCompIso a c M).hom.hom.hom) ≫
      (baseChangeCompIso a c M).inv.hom.hom = y := by
    let d := (Grp.forget _).mapIso (baseChangeCompIso a c M)
    change (y ≫ d.hom) ≫ d.inv = y
    rw [Category.assoc, d.hom_inv_id]
    exact Category.comp_id y
  rw [hz, Over.comp_left]
  simp

variable {k : Type u} [Field k] {I : Type v} [Finite I] {J : Type w} [Finite J]
  {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
  {G : RootDatum I X Y} {H : RootDatum J X Y} {h : IsRootSubdatum G H}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E C : Type t} [Group D] [Group E] [Group C]
  {ρ : EtaleRightTorsor S D} {σ : EtaleRightTorsor S E} {Q : EtaleRightTorsor S C}
  {a : D →* G.Aut} {b : E →* H.Aut} {θ : C →* D} {φ : C →* E}
  {A : ToralTwist f ρ a} {B : ToralTwist f σ b}
  {δ : Q.ChangeOfGroup ρ θ} {τ : Q.ChangeOfGroup σ φ}
  {ν : B.base.bundle ⟶ A.base.bundle} {l : IsFramedTransfer h A B δ τ ν}
  {M : GroupScheme A.base.bundle.left} {N : GroupScheme B.base.bundle.left}
  {e : Evaluation A M} {e' : Evaluation B N}

private theorem eval_transfer {T : Over S} {c : T ⟶ B.base.bundle} {d : T ⟶ A.base.bundle}
    (r : HasTransfer l e e') (p : Frame B τ c) (hcd : c ≫ ν = d)
    (y : Over.mk c.left ⟶ ((baseChange ν.left).obj M).X) (z : Over.mk d.left ⟶ M.X)
    (hz : (baseChangePointsEquiv ν.left M (Over.mk c.left) y).left = z.left) :
    e'.eval p.outer (y ≫ r.hom.hom.hom) = e.eval (p.transfer l hcd).outer z := by
  subst d
  exact (r.matchesTransfer c p y).trans (congrArg (e.eval (p.transfer l rfl).outer)
    (Over.OverMorphism.ext hz))

variable {Z : Scheme.{u}} {g : Z ⟶ S} {c : Over.mk g ⟶ B.base.bundle}
  {W : A.Weyl} {V : B.Weyl} {L : CameralTorus W (c ≫ ν)} {L' : CameralTorus V c}

/-- Lift in the outer torsor determined by a common frame. -/
def Frame.toLift {T : Over S} {b : T ⟶ A.base.bundle} (p : Frame A δ b) : A.Lifts b :=
  ⟨p.lift, p.lift_cover⟩

theorem Frame.ofLift_toLift {T : Over S} {b : T ⟶ A.base.bundle} (p : Frame A δ b) :
    Frame.ofLift p.outer.s p.toLift = p.outer := by
  refine Frame.ext rfl ?_
  exact (A.space.chart p.outer.s).symm_apply_apply p.x

/-- Matching in all common frames, expressed entirely on the two tori. -/
def MatchesTori (l : IsFramedTransfer h A B δ τ ν)
    (L : CameralTorus W (c ≫ ν)) (L' : CameralTorus V c) (m : L.group.toGrp ⟶ L'.group.toGrp) : Prop :=
  ∀ (T : Over Z) (p : Frame B τ (parameter c T)) (y : T ⟶ L.group.X),
    let q := p.transfer l (Category.assoc _ _ _)
    L'.eval p.outer.s p.toLift (y ≫ m.hom.hom) = L.eval q.outer.s q.toLift y

/-- A morphism satisfying the frame rule is independent of the group
schemes used to realize the cameral functors. -/
theorem MatchesTori.unique [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y]
    [Module.Finite ℤ Y] [H.IsReduced] {bH : H.Base} (hk : GoodCharacteristic k bH)
    (hc' : c.left ⁻¹ᵁ B.regular = ⊤) {m n : L.group.toGrp ⟶ L'.group.toGrp}
    (hm : MatchesTori l L L' m) (hn : MatchesTori l L L' n) : m = n := by
  have hV : V.SimplyTransitive := toralTwistTorsor k H bH hk f σ b B V
  let φ' := pairTorsor V c hV hc' (locally_frame_lift bH hk c hc')
  apply (Grp.forget _).map_injective
  apply TwistedGroup.hom_ext_frames (Q.pullback g)
  intro T s y
  apply TwistedGroup.hom_ext_frames φ'
  intro U u i
  let s' := (Q.pullback g).F.map i.op s
  let x : LiftOver c U := pairLift (c := c) u
  let w := Frame.ofLift (τ.map.app _ s') x
  let p : Frame B τ (parameter c U) := ⟨s', w.x, w.covers⟩
  rw [← Category.assoc, ← Category.assoc]
  exact (L'.eval p.outer.s p.toLift).injective
    ((hm U p (i ≫ y)).trans (hn U p (i ≫ y)).symm)

namespace HasTransfer

variable (r : HasTransfer l e e') (he : e.Regular) (he' : e'.Regular)
  (hc : (c ≫ ν).left ⁻¹ᵁ A.regular = ⊤) (hc' : c.left ⁻¹ᵁ B.regular = ⊤)
  (L : CameralTorus W (c ≫ ν)) (L' : CameralTorus V c)

/-- Transfer conjugated by the two regular evaluation isomorphisms. -/
def torusIso : L.group.toGrp ≅ L'.group.toGrp := by
  have := r.atParameter_isIso c.left hc
  exact (he.2 W g (c ≫ ν) hc L).exists.choose.symm ≪≫ asIso (r.atParameter c.left) ≪≫
    (he'.2 V g c hc' L').exists.choose

theorem torusIso_matches : MatchesTori l L L' (r.torusIso he he' hc hc' L L').hom := by
  let i := (he.2 W g (c ≫ ν) hc L).exists.choose
  let j := (he'.2 V g c hc' L').exists.choose
  have hi : e.MatchesTorus (c ≫ ν) L i := (he.2 W g (c ≫ ν) hc L).exists.choose_spec
  have hj : e'.MatchesTorus c L' j := (he'.2 V g c hc' L').exists.choose_spec
  intro T p y
  let q := p.transfer l (Category.assoc _ _ _)
  have hy : ∃ z : T ⟶ ((baseChange (c ≫ ν).left).obj M).X, z ≫ i.hom.hom.hom = y := by
    let d := (Grp.forget _).mapIso i
    refine ⟨y ≫ d.inv, ?_⟩
    change (y ≫ d.inv) ≫ d.hom = y
    rw [Category.assoc, d.inv_hom_id]
    exact Category.comp_id y
  obtain ⟨z, rfl⟩ := hy
  change L'.eval p.outer.s p.toLift ((z ≫ i.hom.hom.hom) ≫
      i.inv.hom.hom ≫ (r.atParameter c.left).hom.hom ≫ j.hom.hom.hom) =
    L.eval q.outer.s q.toLift (z ≫ i.hom.hom.hom)
  have hii : i.hom.hom.hom ≫ i.inv.hom.hom = 𝟙 _ := ((Grp.forget _).mapIso i).hom_inv_id
  rw [Category.assoc, ← Category.assoc i.hom.hom.hom, hii, Category.id_comp,
    ← Category.assoc, hj, hi, Frame.ofLift_toLift, Frame.ofLift_toLift]
  change e'.eval p.outer (baseChangePointsEquiv c.left N T
    (z ≫ (baseChangeCompIso ν.left c.left M).hom.hom.hom ≫
      ((baseChange c.left).map r.hom).hom.hom)) = _
  rw [← Category.assoc, points_map]
  exact eval_transfer r p (Category.assoc _ _ _) _ _ (points_comp ν.left c.left M T z)

theorem torusIso_unique [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y]
    [Module.Finite ℤ Y] [H.IsReduced] {bH : H.Base} (hk : GoodCharacteristic k bH)
    (i : L.group.toGrp ≅ L'.group.toGrp) (hi : MatchesTori l L L' i.hom) :
    i = r.torusIso he he' hc hc' L L' :=
  Iso.ext (hi.unique hk hc' (r.torusIso_matches he he' hc hc' L L'))

end HasTransfer

/-- The ambient regular semisimple open pulls back into the endoscopic
regular semisimple open, also for twisted bases. -/
theorem IsFramedTransfer.preimage_regular [Module.Free ℤ X] [Module.Finite ℤ X] [G.IsReduced]
    (l : IsFramedTransfer h A B δ τ ν) : ν.left ⁻¹ᵁ A.regular ≤ B.regular := by
  have hr : (transferBase k h).left ⁻¹ᵁ toralRegular k G ≤ toralRegular k H := by
    let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    let := finite_weylGroup G
    obtain ⟨F, hF⟩ := (complementaryRoots.{v,w,u,z,u} I J X Y G H h).2.1
    obtain ⟨i, _, _, _, hf⟩ := toralTransferFinite k X Y I J G H h
    obtain ⟨r, _, he⟩ := hf F hF
    change PrimeSpectrum.basicOpen (Subalgebra.inclusion i (rootDiscriminant k G)) ≤
      PrimeSpectrum.basicOpen (rootDiscriminant k H)
    rw [he, PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_mul]
    exact inf_le_left.trans inf_le_left
  obtain ⟨𝒰, h𝒰⟩ := (Q.pullback B.base.bundle.hom).locally_nonempty
  intro z hz
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq z
  let j : Over.mk (𝒰.f i ≫ B.base.bundle.hom) ⟶ B.base.bundle := Over.homMk (𝒰.f i) rfl
  let s : Q.F.obj (Opposite.op (Over.mk (𝒰.f i ≫ B.base.bundle.hom))) := (h𝒰 i).some
  change y ∈ (j ≫ ν).left ⁻¹ᵁ A.regular at hz
  change y ∈ j.left ⁻¹ᵁ B.regular
  obtain ⟨x, hx⟩ := (B.base.chart (τ.map.app _ s)).surjective j
  have hf : ((Over.pullback f).map (transferBase k h)).left ≫ Limits.pullback.fst _ _ =
      Limits.pullback.fst _ _ ≫ (transferBase k h).left := Limits.pullback.lift_fst _ _ _
  rw [← hx, l.1, A.regular_chart, Over.comp_left, Category.assoc, hf,
    ← Category.assoc, Scheme.Hom.comp_preimage] at hz
  rw [← hx, B.regular_chart]
  exact hr hz

theorem IsFramedTransfer.regular [Module.Free ℤ X] [Module.Finite ℤ X] [G.IsReduced]
    (l : IsFramedTransfer h A B δ τ ν) (hc : (c ≫ ν).left ⁻¹ᵁ A.regular = ⊤) :
    c.left ⁻¹ᵁ B.regular = ⊤ := by
  rw [← top_le_iff, ← hc, Over.comp_left, Scheme.Hom.comp_preimage]
  exact fun _ hx => l.preimage_regular hx

/-- The fixed groups suffice to construct the unique torus comparison.
Any transfer of root groups with regular charts gives the same result. -/
theorem IsFramedTransfer.existsUnique_torusIso [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [G.IsReduced] [H.IsReduced]
    (l : IsFramedTransfer h A B δ τ ν)
    (hf : CameralTwistedFixedStatement.{u,t,v,z})
    (hf' : CameralTwistedFixedStatement.{u,t,w,z})
    (ht : CameralTwistedTransferStatement.{u,v,w,z,t})
    {bG : G.Base} {bH : H.Base} (hg : GoodCharacteristic k bG) (hh : GoodCharacteristic k bH)
    (hc : (c ≫ ν).left ⁻¹ᵁ A.regular = ⊤)
    (L : CameralTorus W (c ≫ ν)) (L' : CameralTorus V c) :
    ∃! i : L.group.toGrp ≅ L'.group.toGrp, MatchesTori l L L' i.hom := by
  have hc' := l.regular hc
  obtain ⟨F⟩ := hf k G _ hg f ρ a A
  obtain ⟨F'⟩ := hf' k H _ hh f σ b B
  have he := cameralRegularEvaluation k G _ hg f ρ a A _ _ (.inl F.fixed)
  have he' := cameralRegularEvaluation k H _ hh f σ b B _ _ (.inl F'.fixed)
  have r := ht k h bG bH hg hh l F.evaluation F'.evaluation (.inl ⟨F.fixed, F'.fixed⟩)
  exact ⟨r.torusIso he he' hc hc' L L', r.torusIso_matches he he' hc hc' L L',
    r.torusIso_unique he he' hc hc' L L' hh⟩

end Langlands.Ngo.Cameral

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.TorsorDatum

/-- The canonical isomorphism of the two cameral tori in Lemma 1.9.2,
using the fixed groups and their transfer. -/
theorem IsTransfer.existsUnique_torusIso {D : BasedDatum.{v,u,w}} {k : Type u} [Field k]
    {S : Scheme.{u}} {f : S ⟶ Spec (.of k)}
    {G : EtaleRightTorsor S (basedAutomorphisms D.datum D.base)}
    {d : TorsorDatum D G} {E : d.Associated}
    {A : ToralTwist f G (basedAutomorphisms D.datum D.base).subtype}
    {B : ToralTwist f E.Q (basedAutomorphisms d.H.datum d.H.base).subtype}
    {ν : B.base.bundle ⟶ A.base.bundle} (hν : d.IsTransfer E A B ν)
    (hf : CameralTwistedFixedStatement.{u,max v u w,v,w})
    (ht : CameralTwistedTransferStatement.{u,v,v,w,max v u w})
    (hg : GoodCharacteristic k D.base)
    {Z : Scheme.{u}} {g : Z ⟶ S} {c : Over.mk g ⟶ B.base.bundle}
    (hc : (c ≫ ν).left ⁻¹ᵁ A.regular = ⊤)
    {W : A.Weyl} {V : B.Weyl} (L : CameralTorus W (c ≫ ν)) (L' : CameralTorus V c) :
    ∃! i : L.group.toGrp ≅ L'.group.toGrp, Cameral.MatchesTori hν.framed L L' i.hom :=
  hν.framed.existsUnique_torusIso hf hf ht hg (d.positive.goodCharacteristic hg) hc L L'

end Langlands.Ngo.TorsorDatum
