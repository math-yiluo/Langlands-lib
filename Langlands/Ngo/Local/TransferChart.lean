import Langlands.Ngo.Local.RootChart
import Langlands.Ngo.CameralEndoscopy

/-! # Compatibility of the cameral chart with endoscopic transfer -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open scoped TensorProduct
universe u v w z t

namespace Langlands.Ngo.Cameral

variable {k : Type u} [Field k] {I : Type v} [Finite I] {J : Type w} [Finite J]
  {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
  {G : RootDatum I X Y} {H : RootDatum J X Y} {h : IsRootSubdatum G H}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E C : Type t} [Group D] [Group E] [Group C]
  {ρ : EtaleRightTorsor S D} {σ : EtaleRightTorsor S E} {Q : EtaleRightTorsor S C}
  {a : D →* G.Aut} {b : E →* H.Aut} {θ : C →* D} {φ : C →* E}
  {A : ToralTwist f ρ a} {B : ToralTwist f σ b}
  {δ : Q.ChangeOfGroup ρ θ} {η : Q.ChangeOfGroup σ φ}
  {ν : B.base.bundle ⟶ A.base.bundle} (l : IsFramedTransfer h A B δ η ν)
  {M : GroupScheme A.base.bundle.left} {N : GroupScheme B.base.bundle.left}
  {e : Evaluation A M} {e' : Evaluation B N}
  {T U : Over S} (s : Q.F.obj (op T)) (c : T ⟶ B.base.bundle)

namespace FixedChart

include l in
theorem param_transfer :
    param (δ.map.app _ s) (c ≫ ν) = param (η.map.app _ s) c ≫ (transferBase k h).left := by
  have hc := l.1 s ((B.base.chart (η.map.app _ s)).symm c)
  rw [Equiv.apply_symm_apply] at hc
  unfold param
  rw [(Equiv.symm_apply_eq _).mpr hc, Adjunction.homEquiv_naturality_right_symm]
  rfl

def testHom {R : Type u} [CommRing R] {L L' : CommAlgCat.{u} R} (m : L →+* L')
    (hm : ∀ x, m (algebraMap R L x) = algebraMap R L' x) : L ⟶ L' :=
  CommAlgCat.ofHom ({ m with commutes' := hm } : L →ₐ[R] L')

/-- The identity on functions, changing the structure map using compatibility
of the two parameter charts. -/
def ambientTest (l : IsFramedTransfer h A B δ η ν) (s : Q.F.obj (op T))
    (c : T ⟶ B.base.bundle) :
    test (δ.map.app _ s) (c ≫ ν) ⟶ (transferTest k h).obj (test (η.map.app _ s) c) :=
  testHom (RingHom.id Γ(T.left, ⊤)) (by
      intro x
      have he := congrArg coord (param_transfer l s c)
      change _ = coord (_ ≫ Spec.map (CommRingCat.ofHom
        (Subalgebra.inclusion (invariants_le k h)).toRingHom)) at he
      rw [coord_post] at he
      exact DFunLike.congr_fun he x)

include l in
theorem joint_transfer (g : U ⟶ T) (p : Frame B η (g ≫ c)) (hp : p.s = Q.F.map g.op s) :
    joint s g (p.transfer l (Category.assoc g c ν)) hp = (joint s g p hp).comp
      ((transferRing h (test (η.map.app _ s) c)).comp (coverMap (ambientTest l s c))) := by
  apply tensor_ext
  intro b x
  rw [joint_tmul, RingHom.comp_apply]
  exact (joint_tmul s g p hp b x).symm

omit [Finite I] [Finite J] in
private theorem eval_transfer {R : Type u} [CommRing R] {P : Test k G} {P' : Test k H}
    (q : P ⟶ (transferTest k h).obj P') (a : coverRing k G P →+* R)
    (b : coverRing k H P' →+* R) (hab : a = b.comp ((transferRing h P').comp (coverMap q)))
    (z : fixedPoints k G P) (χ : X) :
    Units.map a.toMonoidHom (z.val (.ofAdd χ)) = Units.map b.toMonoidHom
      ((transferPoints h P' ((fixed k G).map q z)).val (.ofAdd χ)) := by
  subst a
  rfl

include l in
theorem equiv_transfer [IsAffine T.left] (y : families A δ (c ≫ ν)) :
    equiv η s c (transferFamilies l c y) = transferPoints h (test (η.map.app _ s) c)
      ((fixed k G).map (ambientTest l s c) (equiv δ s (c ≫ ν) y)) := by
  apply (matches_unique s _).unique (equiv_spec s (transferFamilies l c y))
  intro U g p hp χ
  refine (equiv_spec s y g (p.transfer l (Category.assoc g c ν)) hp χ).trans ?_
  exact eval_transfer (h := h) (ambientTest l s c) _ _ (joint_transfer l s c g p hp)
    (equiv δ s (c ≫ ν) y) χ

end FixedChart

variable {l} {m : (baseChange ν.left).obj M ⟶ N}

theorem MatchesTransfer.families_eq (hm : MatchesTransfer l e e' m)
    (y : Over.mk c.left ⟶ ((baseChange ν.left).obj M).X) :
    e'.inFrames η c (y ≫ m.hom.hom) = transferFamilies l c
      (e.inFrames δ (c ≫ ν) (baseChangePointsEquiv ν.left M (Over.mk c.left) y)) := by
  apply Subtype.ext
  funext U g p
  have h1 := hm (g ≫ c) p (overParameter g rfl ≫ y)
  rw [Category.assoc, baseChangePointsEquiv_naturality] at h1
  exact h1

open FixedChart

theorem MatchesTransfer.chart (hm : MatchesTransfer l e e' m) (he : e.IsRoot) (he' : e'.IsRoot)
    [IsAffine T.left] (y : Over.mk c.left ⟶ ((baseChange ν.left).obj M).X) :
    he'.chart η s c (y ≫ m.hom.hom) = transferRootPoints h (test (η.map.app _ s) c) (rootMap (ambientTest l s c)
      (he.chart δ s (c ≫ ν) (baseChangePointsEquiv ν.left M (Over.mk c.left) y))) := by
  apply Subtype.ext
  exact (congrArg (equiv η s c) (hm.families_eq c y)).trans (equiv_transfer l s c _)

end Langlands.Ngo.Cameral
