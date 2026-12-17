import Langlands.Ngo.CameralFixedChart
import Langlands.Ngo.CameralRootFrame
import Langlands.Ngo.CameralTwistedRoot

/-! # The cameral root subgroup in a chosen frame -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo.Cameral

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E : Type v} [Group D] {ρ : EtaleRightTorsor S D} [Group E] {Q : EtaleRightTorsor S E}
  {a : D →* P.Aut} {θ : E →* D} {A : ToralTwist f ρ a}
  {δ : Q.ChangeOfGroup ρ θ} {T U : Over S} {c : T ⟶ A.base.bundle} {b : U ⟶ A.base.bundle}
  {M : GroupScheme A.base.bundle.left} {e : Evaluation A M}

namespace FixedChart

private theorem joint_congr (s : Q.F.obj (op T)) (g : U ⟶ T)
    {p q : Frame A δ (g ≫ c)} (hp : p.s = Q.F.map g.op s) (hq : q.s = Q.F.map g.op s)
    (h : p = q) : joint s g p hp = joint s g q hq := by subst q; rfl

private theorem joint_fixed (s : Q.F.obj (op T)) (g : U ⟶ T) (p : Frame A δ (g ≫ c))
    (hp : p.s = Q.F.map g.op s) (i : I) (hi : p.weyl (RootPairing.weylGroup.ofIdx P i) = p)
    {L : Type u} [Field L] (j : Γ(U.left, ⊤) →+* L) :
    ReflectionFixed (j.comp (joint s g p hp)) i := by
  have h := joint_congr s g (p := p.weyl (RootPairing.weylGroup.ofIdx P i)) (q := p) hp hp hi
  rw [joint_weyl] at h
  exact fun t => congrArg j (DFunLike.congr_fun h t)

/-- In a chosen torsor section the reflection tests on geometric frames
are precisely the tests on geometric points of the split cameral cover. -/
theorem mem_root_iff [IsAffine T.left] (s : Q.F.obj (op T)) (y : families A δ c) :
    y ∈ rootFamilies A δ c ↔ equiv δ s c y ∈ rootPoints k P (test (δ.map.app _ s) c) := by
  rw [mem_rootFamilies_iff_frame s y]
  constructor
  · intro h L _ _ x i hi
    let j := Scheme.ΓSpecIso (CommRingCat.of L)
    obtain ⟨r, g, p, hp, hx⟩ := existsFrame δ s c (Spec (.of L)) (j.inv.hom.comp x)
    have hw : p.weyl (RootPairing.weylGroup.ofIdx P i) = p := by
      apply joint_injective s g (p.weyl (RootPairing.weylGroup.ofIdx P i)) (hp := hp) (hp' := hp)
      rw [joint_weyl, hx]
      exact RingHom.ext fun t => congrArg j.inv.hom (hi t)
    have hv := h L r g p hp i hw
    rw [equiv_spec s y g p hp, hx] at hv
    apply j.commRingCatIsoToRingEquiv.symm.injective
    exact (congrArg Units.val hv).trans (map_one j.inv.hom).symm
  · intro h L _ _ r g p hp i hi
    let j := Scheme.ΓSpecIso (CommRingCat.of L)
    have hw := joint_fixed s g p hp i hi (L := L) j.hom.hom
    rw [equiv_spec s y g p hp]
    apply Units.ext
    apply j.commRingCatIsoToRingEquiv.injective
    exact (h L _ i hw).trans (map_one j.hom.hom).symm

end FixedChart

namespace Evaluation

variable (δ) (e)

theorem inFrames_res (g : U ⟶ T) (hc : g ≫ c = b) (y : Over.mk c.left ⟶ M.X) :
    e.inFrames δ b (overParameter g hc ≫ y) = familyRes g hc (e.inFrames δ c y) := by
  subst b
  apply Subtype.ext
  funext V l p
  exact congrArg (e.eval p.outer) (Category.assoc (overParameter l rfl)
    (overParameter g rfl) y).symm

variable {e}
open FixedChart

private def equivToSubgroup {G H J : Type*} [Group G] [Group H] [Group J]
    (m : G →* H) (n : H ≃* J) (K : Subgroup H) (L : Subgroup J)
    (hm : Function.Injective m ∧ m.range = K) (hn : ∀ h, h ∈ K ↔ n h ∈ L) : G ≃* L :=
  let F := (n.toMonoidHom.comp m).codRestrict L fun x =>
    (hn (m x)).mp (by rw [← hm.2]; exact ⟨x, rfl⟩)
  MulEquiv.ofBijective F (by
    constructor
    · exact fun _ _ h => hm.1 (n.injective (congrArg Subtype.val h))
    · intro z
      have hy := (hn (n.symm z.val)).mpr (by simpa only [MulEquiv.apply_symm_apply] using z.property)
      rw [← hm.2] at hy
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, Subtype.ext ((congrArg n hx).trans (n.apply_symm_apply z.val))⟩)

/-- Sections of a root realization over an affine test, in a chosen frame. -/
def IsRoot.chart (he : e.IsRoot) [IsAffine T.left] (s : Q.F.obj (op T)) (c : T ⟶ A.base.bundle) :
    (Over.mk c.left ⟶ M.X) ≃* rootPoints k P (test (δ.map.app _ s) c) :=
  equivToSubgroup (e.inFrames δ c) (equiv δ s c) (rootFamilies A δ c) _ (he δ c)
    (mem_root_iff s)

theorem IsRoot.chart_naturality (he : e.IsRoot) [IsAffine T.left] [IsAffine U.left]
    {s : Q.F.obj (op T)} {t : Q.F.obj (op U)} (g : U ⟶ T) (hs : Q.F.map g.op s = t)
    (hc : g ≫ c = b) (y : Over.mk c.left ⟶ M.X) :
    he.chart δ t b (overParameter g hc ≫ y) = rootMap
      (testMap g ((NatTrans.naturality_apply δ.map g.op s).symm.trans (congrArg (δ.map.app _) hs)) hc)
      (he.chart δ s c y) := by
  apply Subtype.ext
  exact (congrArg (equiv δ t b) (inFrames_res δ e g hc y)).trans
    (equiv_naturality g hs hc (e.inFrames δ c y))

end Evaluation
end Langlands.Ngo.Cameral
