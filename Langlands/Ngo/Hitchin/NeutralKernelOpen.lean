import Langlands.Ngo.Hitchin.NeutralKernelLabels
import Langlands.GroupScheme.SchemeActionOfPointLaws

/-! # Open reductions of the trivial torsor -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.FiniteEtaleImage

namespace Langlands.Ngo.Hitchin.NeutralKernel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

section Open

variable {Y : Scheme.{u}} {H : GroupScheme Y} {Z : Over Y} [ModObj H.X Z]

/-- A stable open which meets every fibre and is simply transitive on
all tests is itself a reduction. -/
lemma openReduction [Flat Z.hom] [LocallyOfFinitePresentation Z.hom] (V : Z.left.Opens)
    (cover : ∀ y : Y, ∃ z ∈ V, Z.hom z = y)
    (stable : ∀ {W : Over Y} (g : W ⟶ H.X) (a : W ⟶ Z), Set.range a.left ⊆ V →
      Set.range (g • a).left ⊆ V)
    (orbit : ∀ {W : Over Y} (a b : W ⟶ Z), Set.range a.left ⊆ V → Set.range b.left ⊆ V →
      ∃! g : W ⟶ H.X, g • a = b) :
    ∃ Q : QuotientObject H Z, IsOpenImmersion Q.a.hom.left ∧ Set.range Q.a.hom.left = V := by
  let U : Over Y := Over.mk (V.ι ≫ Z.hom)
  let j : U ⟶ Z := Over.homMk V.ι rfl
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion V.ι)
  have : Mono j := Over.mono_of_mono_left j
  have hj : Set.range j.left = V := V.range_ι
  have mem {W : Over Y} (a : W ⟶ U) : Set.range (a ≫ j).left ⊆ V := by
    rintro _ ⟨x, rfl⟩
    rw [← hj]
    exact ⟨a.left x, rfl⟩
  let m := liftOver j (fst H.X U • (snd H.X U ≫ j)) (hj.symm ▸ stable _ _ (mem _))
  have act {W : Over Y} (g : W ⟶ H.X) (a : W ⟶ U) :
      lift g a ≫ m ≫ j = g • (a ≫ j) := by
    unfold m
    rw [liftOver_fac, ModObj.comp_smul, lift_fst, lift_snd_assoc]
  let : ModObj H.X U := schemeActionOfPointLaws (H := H) m (by
    intro W a
    apply (cancel_mono j).mp
    rw [Category.assoc, act, one_smul]) (by
    intro W g g' a
    apply (cancel_mono j).mp
    rw [Category.assoc, Category.assoc, act, act, Category.assoc, act, mul_smul])
  have eq {W : Over Y} (g : W ⟶ H.X) (a : W ⟶ U) :
      (g • a) ≫ j = g • (a ≫ j) := (Category.assoc _ m j).trans (act g a)
  have surj : Surjective U.hom := by
    constructor
    intro y
    obtain ⟨z, hz, rfl⟩ := cover y
    exact ⟨⟨z, hz⟩, rfl⟩
  have hs : IsIso (ModObj.leftSMul H.X U) := by
    apply ModObj.isIso_leftSMul_iff.mpr
    intro W a b
    obtain ⟨g, hg, hu⟩ := orbit _ _ (mem a) (mem b)
    exact ⟨g, (cancel_mono j).mp ((eq g a).trans hg),
      fun t ht => hu t ((eq t a).symm.trans (congrArg (· ≫ j) ht))⟩
  let P : FppfTorsor H := ⟨U, inferInstanceAs (Flat (V.ι ≫ Z.hom)),
    inferInstanceAs (LocallyOfFinitePresentation (V.ι ≫ Z.hom)), surj, hs⟩
  exact ⟨⟨P, j, eq⟩, inferInstanceAs (IsOpenImmersion j.left), hj⟩

lemma toOpen (R Q : QuotientObject H Z) (ho : IsOpenImmersion Q.a.hom.left)
    (hr : Set.range R.a.hom.left ⊆ Set.range Q.a.hom.left) : IsIsomorphic R Q := by
  have : Mono Q.a.hom := Over.mono_of_mono_left _
  let a : R.P.EquivariantMap Q.P.X := ⟨liftOver Q.a.hom R.a.hom hr, by
    intro W g x
    apply (cancel_mono Q.a.hom).mp
    rw [Category.assoc, Q.a.equivariant, Category.assoc, liftOver_fac, R.a.equivariant]⟩
  exact ⟨(Groupoid.isoEquivHom R Q).symm ⟨a.toHom, liftOver_fac _ _ _⟩⟩

lemma thin_of_open (R S Q : QuotientObject H Z) (ho : IsOpenImmersion Q.a.hom.left)
    (e : IsIsomorphic S Q) : Subsingleton (R ⟶ S) := by
  have : Mono Q.a.hom := Over.mono_of_mono_left _
  obtain ⟨e⟩ := e
  refine ⟨fun f g => (cancel_mono e.hom).mp ?_⟩
  apply QuotientObject.Hom.ext
  apply FppfTorsor.Hom.ext
  apply Iso.ext
  exact (cancel_mono Q.a.hom).mp ((QuotientObject.Hom.comm (f ≫ e.hom)).trans
    (QuotientObject.Hom.comm (g ≫ e.hom)).symm)

end Open

namespace Support

variable {k : Type u} [Field k] [IsAlgClosed k]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
  {J K : CommGroupScheme X.left} {i : J ⟶ K} [IsAffineHom K.X.hom] [Smooth K.X.hom]
  (D : Support (X := X) K) {T : Over (Spec (.of k))}

abbrev ambient (K : CommGroupScheme X.left) (T : Over (Spec (.of k))) :=
  (CommGroupScheme.baseChange (family X T).hom).obj K

abbrev proj (K : CommGroupScheme X.left) (T : Over (Spec (.of k))) :
    (ambient (X := X) K T).X.left ⟶ K.X.left := pullback.fst K.X.hom (family X T).hom

local notation "A" => ambient (X := X) K T
local notation "π₁" => proj (X := X) K T
local notation "π₂" => param (X := X) T

omit [LocallyOfFiniteType X.hom] [IsAlgClosed k] [IsAffineHom K.X.hom] [Smooth K.X.hom] in
lemma base_eq (z : (A).X.left) : K.X.hom (π₁ z) = (family X T).hom ((A).X.hom z) :=
  congrArg (fun f : (A).X.left ⟶ X.left => f z) (pullback.condition (f := K.X.hom) (g := (family X T).hom))

/-- Impose the prescribed component at each exceptional fibre. -/
def locus (d : LocallyConstant T.left D.M) : (A).X.left.Opens where
  carrier := {z | ∀ v : D.bad, K.X.hom (π₁ z) = v.val →
    D.label v (π₁ z) = d (π₂ ((A).X.hom z)) v}
  is_open' := by
    let badSet (v : D.bad) (c : D.C v) := {z : (A).X.left | K.X.hom (π₁ z) = v.val ∧ D.label v (π₁ z) = c}
    let B (v : D.bad) (c : D.C v) := {z : (A).X.left | d (π₂ ((A).X.hom z)) v ≠ c}
    have cl (v : D.bad) (c : D.C v) : IsClosed (badSet v c ∩ B v c) := by
      refine ((D.label_closed v c).preimage (π₁).continuous).inter ?_
      exact ((d.isLocallyConstant.comp (fun f => f v)).isOpen_fiber c).isClosed_compl.preimage
        ((A).X.hom ≫ π₂).continuous
    convert (isClosed_iUnion_of_finite (fun v => isClosed_iUnion_of_finite (cl v))).isOpen_compl using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_inter_iff, badSet, B]
    constructor
    · rintro h ⟨v, c, ⟨e, rfl⟩, hn⟩
      exact hn (h v e).symm
    · intro h v e
      by_contra hn
      exact h ⟨v, _, ⟨e, rfl⟩, Ne.symm hn⟩

lemma cover (d : LocallyConstant T.left D.M) (y : (family X T).left) :
    ∃ z ∈ D.locus d, (A).X.hom z = y := by
  obtain ⟨p, hp, hd⟩ := D.hit ((family X T).hom y) (d (π₂ y))
  obtain ⟨z, h₁, h₂⟩ := Scheme.Pullback.exists_preimage_pullback p y hp
  change π₁ z = p at h₁
  change (A).X.hom z = y at h₂
  refine ⟨z, ?_, h₂⟩
  intro v hv
  rw [h₁, h₂]
  exact hd v (hp.symm.trans ((congrArg K.X.hom h₁.symm).trans hv))

open TwistBaseChange

variable {W : Over (family X T).left}

omit [LocallyOfFiniteType X.hom] [IsAlgClosed k] [IsAffineHom K.X.hom] [Smooth K.X.hom] in
lemma over_apply {Y : Scheme.{u}} {U V : Over Y} (a : U ⟶ V) (t : U.left) :
    V.hom (a.left t) = U.hom t := congrArg (fun f : U.left ⟶ Y => f t) (Over.w a)

abbrev val (a : W ⟶ (A).X) (t : W.left) (v : D.bad) : D.C v :=
  D.label v (π₁ (a.left t))

omit [IsAffineHom K.X.hom] in
lemma val_mul (a b : W ⟶ (A).X) (t : W.left) (v : D.bad)
    (hv : (family X T).hom (W.hom t) = v.val) :
    D.val (a * b) t v = D.val a t v * D.val b t v := by
  have e : point (family X T).hom K.X W (a * b) =
      point (family X T).hom K.X W a * point (family X T).hom K.X W b :=
    point_binary _ μ[K.X] a b
  change D.label v ((point (family X T).hom K.X W (a * b)).left t) = _
  rw [e]
  exact D.label_mul v (point (family X T).hom K.X W a) (point (family X T).hom K.X W b) t hv

lemma in_locus (a : W ⟶ (A).X) (d : LocallyConstant T.left D.M) :
    Set.range a.left ⊆ D.locus d ↔ ∀ (t : W.left) (v : D.bad),
      (family X T).hom (W.hom t) = v.val → D.val a t v = d (π₂ (W.hom t)) v := by
  constructor
  · intro h t v hv
    rw [← over_apply a t] at hv ⊢
    exact h (Set.mem_range_self t) v ((base_eq _).trans hv)
  · rintro h _ ⟨t, rfl⟩ v hv
    rw [over_apply a t]
    exact h t v (by rw [← over_apply a t]; exact (base_eq _).symm.trans hv)

variable (h : NeutralInclusion i)

local notation "Jₜ" => ambient (X := X) J T

abbrev inc (i : J ⟶ K) (S : Over (Spec (.of k))) :
    (ambient (X := X) J S).X ⟶ (ambient (X := X) K S).X :=
  (Over.pullback (family X S).hom).map (CommGroupScheme.groupHom i).hom.hom

abbrev translation (i : J ⟶ K) (S : Over (Spec (.of k))) :
    ModObj (ambient (X := X) J S).X (ambient (X := X) K S).X :=
  letI := kernelAction X i
  TwistBaseChange.action (family X S).hom J.toGrp K.X

omit [LocallyOfFiniteType X.hom] [IsAlgClosed k] [IsAffineHom K.X.hom] [Smooth K.X.hom] in
lemma translate (g : W ⟶ (Jₜ).X) (a : W ⟶ (A).X) :
    letI := translation (X := X) i T
    g • a = (g ≫ inc (X := X) i T) * a := by
  let _ := kernelAction X i
  apply (point (family X T).hom K.X W).injective
  refine (point_smul _ J.toGrp K.X g a).trans ?_
  refine (kernelAction_apply X i _ _).trans ?_
  refine Eq.trans ?_ (point_binary _ μ[K.X] (g ≫ inc (X := X) i T) a).symm
  exact congrArg (fun z => z * point (family X T).hom K.X W a)
    (point_map _ (CommGroupScheme.groupHom i).hom.hom g).symm

include h in
omit [IsAffineHom K.X.hom] in
lemma val_inc (g : W ⟶ (Jₜ).X) (t : W.left) (v : D.bad)
    (hv : (family X T).hom (W.hom t) = v.val) : D.val (g ≫ inc (X := X) i T) t v = 1 := by
  let a := point (family X T).hom K.X W (g ≫ inc (X := X) i T)
  change D.label v (a.left t) = 1
  apply (D.label_iff h _).mp _ v ((over_apply a t).trans hv)
  unfold a inc
  rw [point_map]
  exact ⟨(point (family X T).hom J.X W g).left t, rfl⟩

include h in
omit [IsAffineHom K.X.hom] in
lemma val_smul (g : W ⟶ (Jₜ).X) (a : W ⟶ (A).X) (t : W.left) (v : D.bad)
    (hv : (family X T).hom (W.hom t) = v.val) :
    letI := translation (X := X) i T
    D.val (g • a) t v = D.val a t v := by
  rw [translate (i := i), D.val_mul _ _ _ _ hv, D.val_inc h _ _ _ hv, one_mul]

include h in
omit [IsAffineHom K.X.hom] in
lemma orbit (a b : W ⟶ (A).X) (hab : ∀ (t : W.left) (v : D.bad),
    (family X T).hom (W.hom t) = v.val → D.val a t v = D.val b t v) :
    letI := translation (X := X) i T
    ∃! g : W ⟶ (Jₜ).X, g • a = b := by
  let _ := kernelAction X i
  let _ := translation (X := X) i T
  let c := b / a
  have he : c * a = b := div_mul_cancel b a
  let f := point (family X T).hom K.X W c
  let j := (CommGroupScheme.groupHom i).hom.hom
  have : IsOpenImmersion j.left := h.neutral.isOpenImmersion
  have : Mono j := Over.mono_of_mono_left _
  have hf : Set.range f.left ⊆ Set.range j.left := by
    rintro _ ⟨t, rfl⟩
    apply (D.label_iff h _).mpr
    intro v hv
    have hv' : (family X T).hom (W.hom t) = v.val := (over_apply f t).symm.trans hv
    change D.val c t v = 1
    apply mul_right_cancel (b := D.val a t v)
    rw [one_mul, ← D.val_mul _ _ _ _ hv', he, hab t v hv']
  let g : W ⟶ (Jₜ).X := (point (family X T).hom J.X W).symm (liftOver j f hf)
  have hg : g ≫ inc (X := X) i T = c := by
    apply (point (family X T).hom K.X W).injective
    unfold inc g
    rw [point_map, Equiv.apply_symm_apply, liftOver_fac]
  refine ⟨g, ?_, ?_⟩
  · exact (translate (X := X) (i := i) g a).trans ((congrArg (· * a) hg).trans he)
  intro g' hg'
  rw [translate (i := i), ← he] at hg'
  have hgg : g' ≫ inc (X := X) i T = g ≫ inc (X := X) i T := (mul_right_cancel hg').trans hg.symm
  apply (point (family X T).hom J.X W).injective
  apply (cancel_mono j).mp
  rw [← point_map, ← point_map]
  exact congrArg _ hgg

include h in
lemma model (d : LocallyConstant T.left D.M) :
    letI := kernelAction X i
    letI := TwistBaseChange.action (family X T).hom J.toGrp K.X
    ∃ Q : picardKernelFiber X i T, IsOpenImmersion Q.a.hom.left ∧
      Set.range Q.a.hom.left = (D.locus d : Set (A).X.left) := by
  let _ := kernelAction X i
  let _ := TwistBaseChange.action (family X T).hom J.toGrp K.X
  have : Flat (A).X.hom := inferInstanceAs (Flat (pullback.snd K.X.hom (family X T).hom))
  have : LocallyOfFinitePresentation (A).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd K.X.hom (family X T).hom))
  let _ := translation (X := X) i T
  refine openReduction (H := (Jₜ).toGrp) (Z := (A).X) (D.locus d) (D.cover d) ?_ ?_
  · intro W g a ha
    apply (D.in_locus _ d).mpr
    intro t v hv
    exact (D.val_smul h g a t v hv).trans ((D.in_locus _ d).mp ha t v hv)
  · intro W a b ha hb
    apply D.orbit h a b
    intro t v hv
    exact ((D.in_locus _ d).mp ha t v hv).trans ((D.in_locus _ d).mp hb t v hv).symm

end Support
end Langlands.Ngo.Hitchin.NeutralKernel
