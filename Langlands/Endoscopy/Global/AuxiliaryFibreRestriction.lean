import Langlands.Endoscopy.Global.AuxiliaryFibreGeneration
import Langlands.Endoscopy.Global.AuxiliarySectionMap
import Langlands.Endoscopy.Global.CanonicalExtensionProof

/-! # Restriction of central projections under maps of auxiliary data -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor (cocharacterMap)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Global.AuxiliaryDualFibre

open AuxiliaryFibreProduct CanonicalExtension SectionMap

variable {F : Type} [Field F] [NumberField F]
local notation "Fbar" => AlgebraicClosure F
local notation "tc" => CommGroupScheme.baseChange (algebraBaseMap F Fbar)

section Characters

variable {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup (Field.absoluteGaloisGroup F)}

omit [NumberField F] in
private theorem character_eq (M : DualModel F G L) (a : Choice F G)
    (f g : L.dual →* ℂˣ) (hf : Continuous fun x => (f x : ℂ))
    (hg : Continuous fun x => (g x : ℂ))
    (h : ∀ z (hz : M.embed a z ∈ L.dual), f ⟨_, hz⟩ = g ⟨_, hz⟩) : f = g := by
  obtain ⟨-, hr, ⟨p, w, hp⟩, hc, -⟩ := M.isDual a
  apply div_eq_one.mp
  refine Langlands.Group.MatrixGroupCharacter.eq_one_of_trivial_on_centralizer L.dual
    (isPolynomiallyDefined_dual M.algebraic) L.connected ((M.embed a).range : Set _)
    (fun _ hx => hr hx) p ?_ _ ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, hp z⟩
  · change Continuous fun x => ((f x * (g x)⁻¹ : ℂˣ) : ℂ)
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    exact hf.mul (hg.inv₀ fun _ => Units.ne_zero _)
  · intro x hx hcomm
    have hxr : x ∈ (M.embed a).range := by
      rw [← hc]
      exact ⟨hx, fun t ht => (hcomm t ht).eq.symm⟩
    obtain ⟨z, rfl⟩ := hxr
    exact div_eq_one.mpr (h z hx)

end Characters

variable {S : Setting F} {D : S.Datum} {R : Realization D}
  {z t : ZExtension R.group.G} {L : MatrixLGroup (Field.absoluteGaloisGroup F)}

private theorem exists_factor (z : ZExtension R.group.G) (a : Choice F z.H) :
    ∃ l : z.Z ⟶ a.torus, CommGroupScheme.groupHom l ≫ a.inclusion = z.i := by
  have h := z.isZExtension.source_reductive
  have := h.smooth
  have := h.isAffineHom
  obtain ⟨l, hl⟩ : ∃ l : z.Z.toGrp ⟶ a.torus.toGrp, l ≫ a.inclusion = z.i :=
    ⟨_, relativeMaximalTorusCentralFactor_comp h.isReductive a.isMaximal.1.relativeTorus
      a.inclusion a.isMaximal.2.1 a.isMaximal.isFibrewiseMaximalTorus z.i z.isZExtension.central⟩
  exact ⟨Additive.ofMul l, hl⟩

section Projection

variable (A : Lift R z) {M : DualModel F t.H L} (P : CentralDualProjection S.projection.toMonoidHom M t.i)
  (i : (A.L.weilPullback S.projection.toMonoidHom).group →* (L.weilPullback S.projection.toMonoidHom).group)

set_option maxHeartbeats 600000 in
private theorem restrict_torus (p : t.H ⟶ z.H) (k : t.Z ⟶ z.Z)
    (hk : CommGroupScheme.groupHom k ≫ z.i = t.i ≫ p)
    (hi : OnTori p M A.model i)
    (pi : ∀ x : (A.L.weilPullback S.projection.toMonoidHom).group, (i x).1.2 = x.1.2) :
    ∃ b : Choice F z.H, ∀ y (hy : (A.model.embed b y, (1 : S.W)) ∈ (A.L.weilPullback S.projection.toMonoidHom).group),
      P.map (i ⟨_, hy⟩) = (A.projection.map ⟨_, hy⟩).comp (cocharacterMap F Fbar k).toMultiplicative := by
  obtain ⟨a, b, r, hr, hir⟩ := hi
  obtain ⟨l, hl⟩ := exists_factor t a
  obtain ⟨m, hm⟩ := exists_factor z b
  have eq : l ≫ r = k ≫ m := by
    have : Mono b.inclusion.hom.hom.left := b.isMaximal.2.1.mono
    have : Mono b.inclusion.hom.hom := Over.mono_of_mono_left _
    have : Mono b.inclusion := (Grp.forget _).mono_of_mono_map (f := b.inclusion) this
    apply Additive.ofMul.injective
    change CommGroupScheme.groupHom l ≫ CommGroupScheme.groupHom r =
      CommGroupScheme.groupHom k ≫ CommGroupScheme.groupHom m
    apply (cancel_mono b.inclusion).mp
    rw [Category.assoc, hr, ← Category.assoc, hl, Category.assoc, hm, hk]
  refine ⟨b, fun y hy => ?_⟩
  let y' := dualPullback a b ((tc).map r) y
  have hval : (i ⟨_, hy⟩).val = (M.embed a y', 1) := Prod.ext (hir y hy) (pi _)
  have hy' : (M.embed a y', (1 : S.W)) ∈ (L.weilPullback S.projection.toMonoidHom).group := hval ▸ (i ⟨_, hy⟩).property
  have he : i ⟨_, hy⟩ = ⟨_, hy'⟩ := Subtype.ext hval
  rw [he, P.torus a l hl _ hy', A.projection.torus b m hm _ hy]
  refine MonoidHom.ext fun x => ?_
  change y (ofAdd ((x.toAdd ≫ (tc).map l) ≫ (tc).map r)) =
    y (ofAdd ((x.toAdd ≫ (tc).map k) ≫ (tc).map m))
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, eq]

set_option maxHeartbeats 650000 in
private theorem restrict_dual (p : t.H ⟶ z.H) (k : t.Z ⟶ z.Z)
    (hk : CommGroupScheme.groupHom k ≫ z.i = t.i ≫ p)
    (hi : OnTori p M A.model i) (ci : Continuous i)
    (pi : ∀ x : (A.L.weilPullback S.projection.toMonoidHom).group, (i x).1.2 = x.1.2)
    (x : (A.L.weilPullback S.projection.toMonoidHom).group) (hx : x.1.2 = 1) :
    P.map (i x) = (A.projection.map x).comp (cocharacterMap F Fbar k).toMultiplicative := by
  obtain ⟨b, hb⟩ := restrict_torus A P i p k hk hi pi
  let incl := includeFibre S.projection.toMonoidHom A.L
  have hmul (g h : A.L.dual) : incl (g * h) = incl g * incl h :=
    Subtype.ext (Prod.ext rfl (mul_one 1).symm)
  have hincl : Continuous incl := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hfst (g : A.L.dual) : (incl g).val.2 = 1 := rfl
  have hg : x.val.1 ∈ A.L.dual := by
    rw [← dual_weilPullback A.L S.projection.toMonoidHom]
    change (x.val.1, (1 : S.W)) ∈ (A.L.weilPullback S.projection.toMonoidHom).group
    rw [← hx]
    exact x.property
  have he : x = incl ⟨x.val.1, hg⟩ := Subtype.ext (Prod.ext rfl hx)
  refine MonoidHom.ext fun y => ?_
  let y' := cocharacterMap F Fbar k y.toAdd
  let f : A.L.dual →* ℂˣ := MonoidHom.mk' (fun g => P.map (i (incl g)) y) (by
    intro g h
    rw [hmul, map_mul, P.cocycle, pi, hfst, dualAct_one_left, MonoidHom.mul_apply])
  let g : A.L.dual →* ℂˣ := MonoidHom.mk' (fun g => A.projection.map (incl g) (ofAdd y')) (by
    intro g h
    rw [hmul, A.projection.cocycle, hfst, dualAct_one_left, MonoidHom.mul_apply])
  have eq : f = g := by
    apply character_eq A.model b f g ((P.continuous y.toAdd).comp (ci.comp hincl))
      ((A.projection.continuous y').comp hincl)
    intro z hz
    exact DFunLike.congr_fun (hb z (incl ⟨_, hz⟩).property) y
  rw [he]
  exact DFunLike.congr_fun eq ⟨_, hg⟩

set_option maxHeartbeats 650000 in
/-- For a normalized map compatible on one pair of maximal tori, the whole
Weil map respects the two kernel projections. -/
theorem restriction_of_onTori (p : t.H ⟶ z.H) (k : t.Z ⟶ z.Z)
    (hk : CommGroupScheme.groupHom k ≫ z.i = t.i ≫ p)
    (hi : OnTori p M A.model i) (ci : Continuous i)
    (pi : ∀ x : (A.L.weilPullback S.projection.toMonoidHom).group, (i x).1.2 = x.1.2)
    (hsp : SplitMap (t := t) A P i)
    (x : (A.L.weilPullback S.projection.toMonoidHom).group) :
    P.map (i x) = (A.projection.map x).comp (cocharacterMap F Fbar k).toMultiplicative := by
  obtain ⟨s, _, hs, _, he⟩ := hsp
  let y : (A.L.weilPullback S.projection.toMonoidHom).group := ⟨(s (S.projection x.val.2), x.val.2), hs.2.1 _⟩
  obtain ⟨-, hA, hP⟩ := he x.val.2 y rfl
  have h : (x * y⁻¹).val.2 = 1 := mul_inv_cancel _
  have hm := restrict_dual A P i p k hk hi ci pi _ h
  calc
    _ = P.map (i (x * y⁻¹ * y)) := by rw [inv_mul_cancel_right]
    _ = (A.projection.map (x * y⁻¹ * y)).comp (cocharacterMap F Fbar k).toMultiplicative := by
      rw [map_mul, P.cocycle, A.projection.cocycle, pi, h, hA, hP,
        dualAct_one_left, dualAct_one_left, hm]
      rfl
    _ = _ := by rw [inv_mul_cancel_right]

end Projection

set_option maxHeartbeats 500000 in
/-- Build the common model from the two normalized maps on tori. The generation
by auxiliary images and the restrictions on the two kernels follow automatically. -/
def commonOfOnTori (A : Lift R z) (B : Lift R t)
    (M : DualModel F (fibre z t).H L)
    (P : CentralDualProjection S.projection.toMonoidHom M (fibre z t).i)
    (i : (A.L.weilPullback S.projection.toMonoidHom).group →*
      (L.weilPullback S.projection.toMonoidHom).group)
    (j : (B.L.weilPullback S.projection.toMonoidHom).group →*
      (L.weilPullback S.projection.toMonoidHom).group)
    (hi : OnTori (left z t) M A.model i) (hj : OnTori (right z t) M B.model j)
    (h : OnTori (fibre z t).p M R.dualModel (i.comp A.embedding))
    (ci : Continuous i) (cj : Continuous j)
    (pi : ∀ x, (i x).1.2 = x.1.2) (pj : ∀ x, (j x).1.2 = x.1.2)
    (ii : Function.Injective i) (ij : Function.Injective j)
    (si : SplitMap (t := fibre z t) A P i) (sj : SplitMap (t := fibre z t) B P j)
    (agree : ∀ x : D.datum.group, x.1.2 = 1 → i (A.embedding x) = j (B.embedding x))
    (generate : ∀ x ∈ (L.weilPullback S.projection.toMonoidHom).dual,
      ∃ c ∈ center (L.weilPullback S.projection.toMonoidHom), ∃ h : D.datum.group,
        h.1.2 = 1 ∧ x = c * (i (A.embedding h)).1.1) : Common A B where
  L := L
  model := M
  projection := P
  maps := compatibleOfOnTori A B M i j hi hj ci cj pi pj ii ij agree generate
  dual_left := hi
  dual_right := hj
  dual := h
  split_left := si
  split_right := sj
  restrict_left := restriction_of_onTori A P i (left z t) _ (kernel_left z t) hi ci pi si
  restrict_right := restriction_of_onTori B P j (right z t) _ (kernel_right z t) hj cj pj sj

end Langlands.Endoscopy.Global.AuxiliaryDualFibre
