import Langlands.Ngo.CameralFixedChart
import Langlands.Ngo.CameralRootFrame

/-! # The geometric root condition in an affine chart -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
universe u v w z

namespace Langlands.Ngo.Cameral.FixedChart

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E : Type v} [Group D] [Group E] {ρ : EtaleRightTorsor S D} {Q : EtaleRightTorsor S E}
  {a : D →* P.Aut} {θ : E →* D} {A : ToralTwist f ρ a}
  {δ : Q.ChangeOfGroup ρ θ} {T : Over S} {c : T ⟶ A.base.bundle}

section Geometric
omit [Finite I]

variable {B : Test k P} {L : Type u} [Field L]

private def fieldPoint (z : coverRing k P B →+* Γ(Spec (CommRingCat.of L), ⊤)) :
    coverRing k P B →+* L :=
  (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom.comp z

private lemma fieldPoint_surjective : Function.Surjective (fieldPoint (B := B) (L := L)) := by
  intro x
  refine ⟨(Scheme.ΓSpecIso _).inv.hom.comp x, ?_⟩
  apply RingHom.ext
  intro t
  exact (Scheme.ΓSpecIso (CommRingCat.of L)).commRingCatIsoToRingEquiv.apply_symm_apply (x t)

private lemma fieldPoint_fixed (z : coverRing k P B →+* Γ(Spec (CommRingCat.of L), ⊤)) (i : I) :
    ReflectionFixed (fieldPoint z) i ↔
      ∀ t, z (FixedWeil.act (toralInvariantAction k P) B (RootPairing.weylGroup.ofIdx P i) t) = z t := by
  exact forall_congr' fun _ =>
    (Scheme.ΓSpecIso (CommRingCat.of L)).commRingCatIsoToRingEquiv.injective.eq_iff

private lemma fieldPoint_value (z : coverRing k P B →+* Γ(Spec (CommRingCat.of L), ⊤))
    (i : I) (χ : fixedPoints k P B) :
    rootValue (fieldPoint z) i χ = 1 ↔
      Units.map z.toMonoidHom (χ.val (.ofAdd (P.root i))) = 1 := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of L)).commRingCatIsoToRingEquiv
  change e (z (χ.val (.ofAdd (P.root i)))) = 1 ↔ _
  rw [← map_one e, e.injective.eq_iff, Units.ext_iff]
  rfl

end Geometric

private lemma joint_fixed {L : Type u} [Field L] {r : Spec (.of L) ⟶ S}
    (s : Q.F.obj (op T)) (g : Over.mk r ⟶ T) (p : Frame A δ (g ≫ c))
    (hp : p.s = Q.F.map g.op s) (i : I) :
    ReflectionFixed (fieldPoint (joint s g p hp)) i ↔ p.weyl (RootPairing.weylGroup.ofIdx P i) = p := by
  rw [fieldPoint_fixed]
  let w := RootPairing.weylGroup.ofIdx P i
  have eq : (∀ t, joint s g p hp (FixedWeil.act (toralInvariantAction k P) _ w t) =
      joint s g p hp t) ↔ joint s g (p.weyl w) hp = joint s g p hp := by
    rw [joint_weyl]
    exact ⟨fun h => RingHom.ext h, fun h t => DFunLike.congr_fun h t⟩
  have congr_joint (p' : Frame A δ (g ≫ c)) (hp' : p'.s = Q.F.map g.op s) (h : p' = p) :
      joint s g p' hp' = joint s g p hp := by
    subst p'
    rfl
  exact eq.trans ⟨fun h => joint_injective s g _ h, congr_joint (p.weyl w) hp⟩

private lemma exists_geometric_frame [IsAffine T.left] (δ : Q.ChangeOfGroup ρ θ)
    (s : Q.F.obj (op T)) (c : T ⟶ A.base.bundle) {L : Type u} [Field L]
    (x : coverRing k P (test (δ.map.app _ s) c) →+* L) :
    ∃ (r : Spec (.of L) ⟶ S) (g : Over.mk r ⟶ T) (p : Frame A δ (g ≫ c))
      (hp : p.s = Q.F.map g.op s), fieldPoint (joint s g p hp) = x := by
  obtain ⟨z, hz⟩ := fieldPoint_surjective (B := test (δ.map.app _ s) c) (L := L) x
  obtain ⟨r, g, p, hp, he⟩ := existsFrame δ s c (Spec (.of L)) z
  exact ⟨r, g, p, hp, (congrArg fieldPoint he).trans hz⟩

private lemma joint_value [IsAffine T.left] {L : Type u} [Field L] {r : Spec (.of L) ⟶ S}
    (s : Q.F.obj (op T)) (y : families A δ c) (g : Over.mk r ⟶ T) (p : Frame A δ (g ≫ c))
    (hp : p.s = Q.F.map g.op s) (i : I) :
    rootValue (fieldPoint (joint s g p hp)) i (equiv δ s c y) = 1 ↔
      y.val _ g p (.ofAdd (P.root i)) = 1 := by
  refine (fieldPoint_value (joint s g p hp) i (equiv δ s c y)).trans ?_
  exact (congrArg (· = 1) (equiv_spec s y g p hp (P.root i))).symm.to_iff

/-- On an affine test with an auxiliary section, the fixed chart equivalence
identifies the subgroups defined by the geometric root conditions. -/
theorem mem_rootFamilies_iff_rootPoints [IsAffine T.left] (δ : Q.ChangeOfGroup ρ θ)
    (s : Q.F.obj (op T)) (c : T ⟶ A.base.bundle) (y : families A δ c) :
    y ∈ rootFamilies A δ c ↔ equiv δ s c y ∈ rootPoints k P (test (δ.map.app _ s) c) := by
  refine (mem_rootFamilies_iff_frame s y).trans ?_
  constructor
  · intro hy L _ _ x i hi
    obtain ⟨r, g, p, hp, hx⟩ := exists_geometric_frame δ s c x
    rw [← hx] at hi ⊢
    exact (joint_value s y g p hp i).mpr (hy L r g p hp i ((joint_fixed s g p hp i).mp hi))
  · intro hy L _ _ r g p hp i hi
    exact (joint_value s y g p hp i).mp (hy L _ i ((joint_fixed s g p hp i).mpr hi))

end Langlands.Ngo.Cameral.FixedChart
