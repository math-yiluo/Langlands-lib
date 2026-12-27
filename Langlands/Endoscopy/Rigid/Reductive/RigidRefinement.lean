import Langlands.Endoscopy.Rigid.Reductive.LatticeRefinement
import Langlands.Endoscopy.Rigid.ReductiveLift

/-! # Compatible refinement of two rigid cohomology classes -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.ReductiveObject

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open GroupScheme.ZExtensionPullback TwistedConjugacy ReductiveLattice
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {X Y : ReductiveObject F} {W : UExtension F K}

local notation "𝔸" => CommAlgCat.of F K
local notation "Pts" G:max => affinePoints G 𝔸

section Pair

/-- Change the representative of a rigid class by a point of the group.
Centrality keeps the restriction to `u` unchanged. -/
def rigidConjugate (hY : Y.IsValid K)
    (c : RigidCocycle W (Pts Y.G) (pointSubgroup K Y.z)) (a : Pts Y.G) :
    RigidCocycle W (Pts Y.G) (pointSubgroup K Y.z) := by
  let d : Cocycle W.carrier (Pts Y.G) :=
    ⟨fun w => a⁻¹ * c.val.val w * w • a, fun w v => by
      dsimp only
      rw [c.val.property, mul_smul, smul_mul', smul_mul', smul_inv']
      group⟩
  have := hY.reductive.isAffineHom
  have := hY.reductive.smooth
  have hloc : IsLocallyConstant (fun w : W.carrier => w • a) :=
    (QuotientMap.smul_isLocallyConstant Y.G a).comp_continuous W.continuous_proj
  refine ⟨d, ?_⟩
  obtain ⟨hc, φ, hφ, hZ, he⟩ := c.property
  refine ⟨(hc.comp (fun x => a⁻¹ * x)).mul hloc, φ, hφ, hZ, fun x => ?_⟩
  change a⁻¹ * c.val.val (W.incl x) * W.incl x • a = φ x
  have hm := Subgroup.mem_center_iff.mp (pointSubgroup_le_center hY.central (hZ x)) a
  rw [W.smul_def, W.proj_incl, one_smul, he, mul_assoc, ← hm, inv_mul_cancel_left]

@[simp] theorem rigidConjugate_class (hY : Y.IsValid K)
    (c : RigidCocycle W (Pts Y.G) (pointSubgroup K Y.z)) (a : Pts Y.G) :
    (Quotient.mk _ (rigidConjugate hY c a) : SchemeRigidH1 W Y.z) = Quotient.mk _ c :=
  Eq.symm (Quotient.sound ⟨a, fun _ => rfl⟩)

variable {V L : GroupScheme (Spec (CommRingCat.of F))}
  {j : X.Z ⟶ L} {l : L ⟶ X.G} {r : L ⟶ Y.G} {f : X.G ⟶ V} {p : Y.G ⟶ V}
  {g : X.Z ⟶ Y.Z}

/-- Pair two representatives whose values agree in the base group. The
restriction of the second one is forced by that of the first, since its
central subgroup embeds in the base. -/
private theorem pair_over [CharZero F] (hX : X.IsValid K)
    (pb : IsPullback l.hom.hom r.hom.hom f.hom.hom p.hom.hom)
    (hl : j ≫ l = X.z) (hr : j ≫ r = g ≫ Y.z) (hp : Mono (Y.z ≫ p).hom.hom)
    (c : RigidCocycle W (Pts X.G) (pointSubgroup K X.z))
    (d : RigidCocycle W (Pts Y.G) (pointSubgroup K Y.z))
    (he : ∀ w, c.val.val w ≫ f.hom.hom = d.val.val w ≫ p.hom.hom) :
    ∃ v : SchemeRigidH1 W j,
      schemeMap W j X.z l (𝟙 X.Z) (by rw [hl, Category.id_comp]) v = Quotient.mk _ c ∧
      schemeMap W j Y.z r g hr v = Quotient.mk _ d := by
  let e : W.carrier → Pts L := fun w => pb.lift _ _ (he w)
  have el (w : W.carrier) : e w ≫ l.hom.hom = c.val.val w := pb.lift_fst _ _ (he w)
  have er (w : W.carrier) : e w ≫ r.hom.hom = d.val.val w := pb.lift_snd _ _ (he w)
  have hmul (v w : W.carrier) : e (v * w) = e v * v • e w := by
    apply pb.hom_ext
    · rw [el, MonObj.mul_comp, el, c.val.property]
      change _ = _ * ((GaloisCocycle.arrow F K (W.proj v) ≫ e w) ≫ _)
      rw [Category.assoc, el]
      rfl
    · rw [er, MonObj.mul_comp, er, d.val.property]
      change _ = _ * ((GaloisCocycle.arrow F K (W.proj v) ≫ e w) ≫ _)
      rw [Category.assoc, er]
      rfl
  have hloc : IsLocallyConstant e := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun v => ?_
    filter_upwards [c.property.1.eventually_eq v, d.property.1.eventually_eq v] with w hw hw'
    exact pb.hom_ext (by rw [el, el, hw]) (by rw [er, er, hw'])
  obtain ⟨i, a, ha⟩ := restriction_level hX c
  let ψ := (X.Z.affinePointsTarget j 𝔸).comp a
  have hrig : IsRigidCocycle W _ (pointSubgroup K j) ⟨e, hmul⟩ := by
    refine ⟨hloc, ψ.comp (levelProj i), ⟨i, ψ, rfl⟩, fun x => ⟨a (levelProj i x), rfl⟩,
      fun x => ?_⟩
    change e (W.incl x) = a (levelProj i x) ≫ j.hom.hom
    apply pb.hom_ext
    · rw [el, Category.assoc, ← Grp.comp_hom_hom, hl, ha]
    · obtain ⟨v, hv⟩ := restrictCocycle_mem W d x
      change v ≫ Y.z.hom.hom = d.val.val (W.incl x) at hv
      have hv' : v = a (levelProj i x) ≫ g.hom.hom := by
        apply (cancel_mono (Y.z ≫ p).hom.hom).mp
        rw [Grp.comp_hom_hom, ← Category.assoc, hv, ← he, ha, Category.assoc,
          ← hl, Grp.comp_hom_hom, Category.assoc, pb.w, ← Category.assoc j.hom.hom,
          ← Grp.comp_hom_hom, hr, Grp.comp_hom_hom, Category.assoc, Category.assoc]
      rw [er, ← hv, hv', Category.assoc, Category.assoc, ← Grp.comp_hom_hom g, ← hr,
        Grp.comp_hom_hom]
  refine ⟨Quotient.mk _ ⟨⟨e, hmul⟩, hrig⟩, ?_, ?_⟩
  · apply congrArg (Quotient.mk _)
    exact Subtype.ext (Subtype.ext (funext el))
  · apply congrArg (Quotient.mk _)
    exact Subtype.ext (Subtype.ext (funext er))

/-- Lift the conjugating point before taking the pair. -/
private theorem pair_over_conjugate [CharZero F] (hX : X.IsValid K) (hY : Y.IsValid K)
    (pb : IsPullback l.hom.hom r.hom.hom f.hom.hom p.hom.hom)
    (hl : j ≫ l = X.z) (hr : j ≫ r = g ≫ Y.z) (hp : Mono (Y.z ≫ p).hom.hom)
    (hs : Function.Surjective (Y.G.affinePointsTarget p 𝔸))
    (c : RigidCocycle W (Pts X.G) (pointSubgroup K X.z))
    (d : RigidCocycle W (Pts Y.G) (pointSubgroup K Y.z)) (a : Pts V)
    (ha : ∀ w, c.val.val w ≫ f.hom.hom = a⁻¹ * (d.val.val w ≫ p.hom.hom) * w • a) :
    ∃ v : SchemeRigidH1 W j,
      schemeMap W j X.z l (𝟙 X.Z) (by rw [hl, Category.id_comp]) v = Quotient.mk _ c ∧
      schemeMap W j Y.z r g hr v = Quotient.mk _ d := by
  obtain ⟨b, hb⟩ := hs a
  have he (w : W.carrier) : c.val.val w ≫ f.hom.hom =
      (rigidConjugate hY d b).val.val w ≫ p.hom.hom := by
    let q := Y.G.affinePointsTarget p 𝔸
    have hq : q (w • b) = w • q b := affinePointsTarget_smul p (W.proj w) b
    change q b = a at hb
    change _ = q (b⁻¹ * d.val.val w * w • b)
    rw [map_mul, map_mul, map_inv, hq, hb]
    exact ha w
  obtain ⟨v, hv, hv'⟩ := pair_over hX pb hl hr hp c (rigidConjugate hY d b) he
  exact ⟨v, hv, hv'.trans (rigidConjugate_class hY d b)⟩

end Pair

variable (hX : X.IsValid K) (hY : Y.IsValid K)
  (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range X.z) X.q)
  (hq' : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range Y.z) Y.q)
  (f : X.G ⟶ Y.G) (b : X.Gbar ⟶ Y.Gbar) (sq : X.q ≫ b = f ≫ Y.q)
  (g : X.Z ⟶ Y.Z) (hz : X.z ≫ f = g ≫ Y.z)
  (z : ZExtension X.Gbar) (t : ZExtension Y.Gbar)

local notation "π₁" a:max c:max => (subgroupIntersectionFst a c)
local notation "π₂" a:max c:max => (subgroupIntersectionSnd a c)

section Square

variable (w : ZExtension X.Gbar) (r : w.H ⟶ z.H) (s : w.H ⟶ t.H)
  (hr : r ≫ z.p = w.p) (hs : s ≫ t.p = w.p ≫ b)

local notation "L" => (pullHom hX hX hq hq (𝟙 _) (𝟙 _)
  (Eq.trans (Category.comp_id _) (Eq.symm (Category.id_comp _))) w z r
  (Eq.trans hr (Eq.symm (Category.comp_id _))))
local notation "R" => (pullHom hX hY hq hq' f b sq w t s hs)

omit [IsSepClosure F K] in
/-- Base changing the fibre product of the two upper groups gives the
fibre product of the corresponding pullbacks over the target group. -/
theorem pullHom_isPullback
    (pb : IsPullback r.hom.hom s.hom.hom (z.p ≫ b).hom.hom t.p.hom.hom) :
    IsPullback (L).hom.hom (R).hom.hom (π₁ X.q z.p ≫ f).hom.hom (π₁ Y.q t.p).hom.hom := by
  have h₁ : IsPullback (L).hom.hom (π₂ X.q w.p).hom.hom (π₂ X.q z.p).hom.hom r.hom.hom := by
    refine IsPullback.of_right ?_ ?_ (subgroupIntersection_isPullback X.q z.p)
    · rw [← Grp.comp_hom_hom, pullHom_fst, Category.comp_id, ← Grp.comp_hom_hom, hr]
      exact subgroupIntersection_isPullback X.q w.p
    · rw [← Grp.comp_hom_hom, pullHom_snd, Grp.comp_hom_hom]
  have h₂ := h₁.flip.paste_horiz pb.flip
  apply IsPullback.flip
  refine IsPullback.of_right ?_ ?_ (subgroupIntersection_isPullback Y.q t.p).flip
  · have he : (π₁ X.q z.p ≫ f) ≫ Y.q = π₂ X.q z.p ≫ (z.p ≫ b) := by
      rw [Category.assoc, ← sq, ← Category.assoc, subgroupIntersection_condition, Category.assoc]
    rw [← Grp.comp_hom_hom, pullHom_snd, Grp.comp_hom_hom, ← Grp.comp_hom_hom (π₁ X.q z.p ≫ f),
      he, Grp.comp_hom_hom]
    exact h₂
  · rw [← Grp.comp_hom_hom, pullHom_fst, ← Grp.comp_hom_hom, ← Category.assoc,
      pullHom_fst, Category.comp_id]

end Square

omit [IsSepClosure F K] in
/-- The projection of the pullback of a z-extension is surjective on points. -/
theorem pull_fst_surjective [IsAlgClosed K] : Function.Surjective
    ((subgroupIntersection Y.q t.p).affinePointsTarget (π₁ Y.q t.p) 𝔸) := by
  intro a
  obtain ⟨d, hd⟩ := quotient_points (K := K) t.isZExtension.source_reductive
    t.isZExtension.target_reductive t.isZExtension.quotient (a ≫ Y.q.hom.hom)
  let pb := subgroupIntersection_isPullback Y.q t.p
  exact ⟨pb.lift a d hd.symm, pb.lift_fst a d hd.symm⟩

/-- Two rigid classes agreeing after projection along a morphism of reductive
objects have a simultaneous lift to the pullback of a common z-extension. -/
theorem exists_rigid_refinement [CharZero F]
    (x : SchemeRigidH1 W (pullZ hq z)) (x' : SchemeRigidH1 W (pullZ hq' t))
    (he : schemeMap W X.z Y.z f g hz
      (schemeMap W (pullZ hq z) X.z (π₁ X.q z.p) (𝟙 X.Z)
        (by rw [pullZ_fst, Category.id_comp]) x) =
      schemeMap W (pullZ hq' t) Y.z (π₁ Y.q t.p) (𝟙 Y.Z)
        (by rw [pullZ_fst, Category.id_comp]) x') :
    ∃ (w : ZExtension X.Gbar) (r : w.H ⟶ z.H) (s : w.H ⟶ t.H)
      (hr : r ≫ z.p = w.p) (hs : s ≫ t.p = w.p ≫ b) (v : SchemeRigidH1 W (pullZ hq w)),
      schemeMap W (pullZ hq w) (pullZ hq z)
        (pullHom hX hX hq hq (𝟙 _) (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
          w z r (by rw [hr, Category.comp_id])) (𝟙 X.Z)
        (pullHom_z hX hX hq hq (𝟙 _) (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
          w z r (by rw [hr, Category.comp_id]) (𝟙 X.Z) (by rw [Category.comp_id, Category.id_comp])) v = x ∧
      schemeMap W (pullZ hq w) (pullZ hq' t) (pullHom hX hY hq hq' f b sq w t s hs) g
        (pullHom_z hX hY hq hq' f b sq w t s hs g hz) v = x' := by
  have := IsAlgClosure.isAlgClosed (R := F) (K := K)
  let w := refinement z t b
  let r := first z t b
  let s := second z t b
  have hr : r ≫ z.p = w.p := rfl
  have hs : s ≫ t.p = w.p ≫ b := second_comp z t b
  have pb := pullHom_isPullback hX hY hq hq' f b sq z t w r s hr hs
    (subgroupIntersection_isPullback (z.p ≫ b) t.p)
  have hl : pullZ hq w ≫ pullHom hX hX hq hq (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, Category.id_comp]) w z r (by rw [hr, Category.comp_id]) =
      pullZ hq z := by
    exact (pullHom_z hX hX hq hq (𝟙 _) (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
      w z r (by rw [hr, Category.comp_id]) (𝟙 X.Z)
      (by rw [Category.comp_id, Category.id_comp])).trans (Category.id_comp _)
  have hp : Mono (pullZ hq' t ≫ π₁ Y.q t.p).hom.hom := by rw [pullZ_fst]; exact hY.mono
  induction x using Quotient.inductionOn with
  | h c =>
  induction x' using Quotient.inductionOn with
  | h d =>
  obtain ⟨a, ha⟩ := Quotient.exact he.symm
  refine ⟨w, r, s, hr, hs, ?_⟩
  apply pair_over_conjugate (pull_valid hX hq z) (pull_valid hY hq' t) pb hl
    (pullHom_z hX hY hq hq' f b sq w t s hs g hz) hp (pull_fst_surjective t) c d a
  intro v
  rw [Grp.comp_hom_hom, ← Category.assoc]
  exact ha v

end Langlands.Endoscopy.Rigid.ReductiveObject
