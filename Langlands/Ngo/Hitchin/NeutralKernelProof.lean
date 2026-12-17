import Langlands.Ngo.Hitchin.NeutralKernelOpen
import Langlands.GroupScheme.TorsorTwistProof

/-! # Finite étale representation of the kernel for the neutral inclusion -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.FiniteEtaleImage
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace NeutralKernel

/-- A map from a cover to a finite set descends on a closed fibre when its
level sets there are closed and it is constant above every base point. -/
private lemma descend {P Y T : Scheme.{u}} {C : Type u} [Finite C]
    (p : P ⟶ Y) [Flat p] [LocallyOfFinitePresentation p] [Surjective p]
    (π : Y ⟶ T) (s : Set Y) (a : P → C)
    (hs : ∃ σ : T ⟶ Y, (∀ t, σ t ∈ s) ∧ (∀ y ∈ s, σ (π y) = y) ∧ (∀ t, π (σ t) = t))
    (hc : ∀ c : C, IsClosed {z : P | p z ∈ s ∧ a z = c})
    (he : ∀ x y : P, p x = p y → p x ∈ s → a x = a y) :
    ∃! d : LocallyConstant T C, ∀ z : P, p z ∈ s → a z = d (π (p z)) := by
  obtain ⟨σ, hσ, hσπ, hπσ⟩ := hs
  choose f hf using p.surjective
  let b : Y → C := fun y => a (f y)
  have hb (z : P) (hz : p z ∈ s) : a z = b (p z) := he _ _ (hf _).symm hz
  have cl (c : C) : IsClosed {y : Y | y ∈ s ∧ b y = c} := by
    apply (p.isOpenMap.isQuotientMap p.continuous p.surjective).isClosed_preimage.mp
    convert hc c using 1
    ext z
    exact and_congr_right fun hz => by rw [hb z hz]
  have const : IsLocallyConstant (fun t => b (σ t)) := by
    intro U
    have hcl : IsClosed (⋃ c : (Uᶜ : Set C), {t : T | b (σ t) = c.val}) := by
      apply isClosed_iUnion_of_finite
      intro c
      convert (cl c.val).preimage σ.continuous using 1
      ext t
      exact (and_iff_right (hσ t)).symm
    convert hcl.isOpen_compl using 1
    ext t
    simp
    exact ⟨fun h i hi eq => hi (eq ▸ h), fun h => Classical.byContradiction fun hn => h _ hn rfl⟩
  let d : LocallyConstant T C := ⟨_, const⟩
  have hd (z : P) (hz : p z ∈ s) : a z = d (π (p z)) := by
    change a z = b (σ (π (p z)))
    rw [hσπ _ hz, hb z hz]
  refine ⟨d, hd, ?_⟩
  intro e he'
  ext t
  obtain ⟨z, hz⟩ := p.surjective (σ t)
  have hm : p z ∈ s := hz.symm ▸ hσ t
  have ht := (he' z hm).symm.trans (hd z hm)
  rwa [hz, hπσ] at ht

namespace Support

variable {k : Type u} [Field k] [IsAlgClosed k]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
  {J K : CommGroupScheme X.left} {i : J ⟶ K} [IsAffineHom K.X.hom] [Smooth K.X.hom]
  (D : Support (X := X) K) (h : NeutralInclusion i) {T : Over (Spec (.of k))}

local notation "A" => ambient (X := X) K T
local notation "Jₜ" => ambient (X := X) J T
local notation "π₁" => proj (X := X) K T
local notation "π₂" => param (X := X) T

abbrev torsor (R : picardKernelFiber X i T) : FppfTorsor (Jₜ).toGrp :=
  PicardKernelRepresentation.underlying R

abbrev arrow (R : picardKernelFiber X i T) : (torsor R).X ⟶ (A).X :=
  letI := kernelAction X i
  letI := TwistBaseChange.action (family X T).hom J.toGrp K.X
  R.a.hom

omit [LocallyOfFiniteType X.hom] [IsAlgClosed k] [IsAffineHom K.X.hom] [Smooth K.X.hom] in
lemma equiv (R : picardKernelFiber X i T) {W : Over (family X T).left}
    (g : W ⟶ (Jₜ).X) (a : W ⟶ (torsor R).X) :
    letI := translation (X := X) i T
    (g • a) ≫ arrow R = g • (a ≫ arrow R) := by
  let _ := kernelAction X i
  let _ := TwistBaseChange.action (family X T).hom J.toGrp K.X
  exact R.a.equivariant g a

include h in
omit [IsAffineHom K.X.hom] in
/-- The component value is independent of the point on the torsor above a given point. -/
lemma invariant (R : picardKernelFiber X i T) (v : D.bad)
    (x y : (torsor R).X.left) (e : (torsor R).X.hom x = (torsor R).X.hom y)
    (hv : (family X T).hom ((torsor R).X.hom x) = v.val) :
    D.val (arrow R) x v = D.val (arrow R) y v := by
  let P := (torsor R).X
  obtain ⟨w, hx, hy⟩ := Scheme.Pullback.exists_preimage_pullback x y e
  let a := fst P P
  let b := snd P P
  change a.left w = x at hx
  change b.left w = y at hy
  have hw : (family X T).hom ((P ⊗ P).hom w) = v.val := by
    rw [← over_apply a w, hx]; exact hv
  obtain ⟨g, hg, _⟩ := (torsor R).simplyTransitive a b
  rw [← hx, ← hy]
  change D.val (a ≫ arrow R) w v = D.val (b ≫ arrow R) w v
  rw [← hg, equiv R, D.val_smul h g _ _ _ hw]

def Fits (R : picardKernelFiber X i T) (d : LocallyConstant T.left D.M) : Prop :=
  Set.range (arrow R).left ⊆ D.locus d

include h in
lemma classify (R : picardKernelFiber X i T) : ∃! d, D.Fits R d := by
  let P := (torsor R).X
  have step (v : D.bad) : ∃! d : LocallyConstant T.left (D.C v), ∀ z : P.left,
      (family X T).hom (P.hom z) = v.val → D.val (arrow R) z v = d (π₂ (P.hom z)) := by
    apply descend P.hom π₂ {y | (family X T).hom y = v.val} (fun z => D.val (arrow R) z v)
      (D.atPoint v T) _ (D.invariant h R v)
    intro c
    convert (D.label_closed v c).preimage ((arrow R).left ≫ π₁).continuous using 1
    ext z
    change ((family X T).hom (P.hom z) = v.val ∧ _) ↔
      K.X.hom (π₁ ((arrow R).left z)) = v.val ∧ _
    rw [base_eq, over_apply]
    rfl
  choose d hd hu using step
  let f (t : T.left) : D.M := fun v => d v t
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_exists_open f).mpr
    intro t
    refine ⟨⋂ v : D.bad, {s | d v s = d v t},
      isOpen_iInter_of_finite fun v => (d v).isLocallyConstant.isOpen_fiber _,
      Set.mem_iInter.mpr fun _ => rfl, fun s hs => ?_⟩
    exact funext fun v => Set.mem_iInter.mp hs v
  refine ⟨⟨f, hf⟩, (D.in_locus _ _).mpr (fun z v => hd v z), ?_⟩
  intro e he
  ext t v
  exact DFunLike.congr_fun (hu v (e.map (fun a : D.M => a v))
    (fun z => (D.in_locus _ _).mp he z v)) t

/-- The tuple of components of a reduction, locally constant in the parameter. -/
def code (h : NeutralInclusion i) (R : picardKernelFiber X i T) : LocallyConstant T.left D.M :=
  (D.classify h R).exists.choose

include h

lemma code_fits (R : picardKernelFiber X i T) : D.Fits R (D.code h R) :=
  (D.classify h R).exists.choose_spec

lemma code_eq (R : picardKernelFiber X i T) {d : LocallyConstant T.left D.M}
    (hd : D.Fits R d) : D.code h R = d :=
  (D.classify h R).unique (D.code_fits h R) hd

lemma code_eq_iff (R S : picardKernelFiber X i T) :
    D.code h R = D.code h S ↔ IsIsomorphic R S := by
  let _ := kernelAction X i
  let _ := TwistBaseChange.action (family X T).hom J.toGrp K.X
  constructor
  · intro e
    obtain ⟨Q, ho, hr⟩ := D.model h (D.code h S)
    obtain ⟨a⟩ := toOpen R Q ho (by rw [hr, ← e]; exact D.code_fits h R)
    obtain ⟨b⟩ := toOpen S Q ho (by rw [hr]; exact D.code_fits h S)
    exact ⟨a ≪≫ b.symm⟩
  · rintro ⟨e⟩
    apply D.code_eq h
    change Set.range R.a.hom.left ⊆ _
    rw [← e.hom.comm]
    rintro _ ⟨z, rfl⟩
    exact D.code_fits h S ⟨e.hom.e.iso.hom.left z, rfl⟩

lemma code_surjective : Function.Surjective (D.code h (T := T)) := by
  let _ := kernelAction X i
  let _ := TwistBaseChange.action (family X T).hom J.toGrp K.X
  intro d
  obtain ⟨Q, _, hr⟩ := D.model h d
  exact ⟨Q, D.code_eq h Q hr.subset⟩

include D in
lemma thin (R S : picardKernelFiber X i T) : Subsingleton (R ⟶ S) := by
  let _ := kernelAction X i
  let _ := TwistBaseChange.action (family X T).hom J.toGrp K.X
  obtain ⟨Q, ho, hr⟩ := D.model h (D.code h S)
  exact thin_of_open R S Q ho (toOpen S Q ho (by rw [hr]; exact D.code_fits h S))

lemma code_restrict {U : Over (Spec (.of k))} (f : U ⟶ T) (R : picardKernelFiber X i T) :
    letI := kernelAction X i
    D.code h (T := U) (QuotientObject.restrict J.toGrp K.X ((Over.pullback X.hom).map f) R) =
      (D.code h R).comap f.left.base.hom := by
  let _ := kernelAction X i
  let _ := TwistBaseChange.action (family X T).hom J.toGrp K.X
  let g : family X U ⟶ family X T := (Over.pullback X.hom).map f
  let R' : picardKernelFiber X i U := QuotientObject.restrict J.toGrp K.X g R
  let p : (torsor R').X.left ⟶ (torsor R).X.left := FppfTorsor.projection J.toGrp g R.P
  have ha : (arrow R').left ≫ proj (X := X) K U = p ≫ (arrow R).left ≫ π₁ :=
    QuotientObject.restrict_fst J.toGrp K.X g R
  have hp : p ≫ (torsor R).X.hom = (torsor R').X.hom ≫ g.left :=
    pullback.condition
  have hg : g.left ≫ π₂ = param (X := X) U ≫ f.left := pullback.lift_fst _ _ _
  apply D.code_eq h R'
  apply (D.in_locus _ _).mpr
  intro z v hv
  have ep : (torsor R).X.hom (p z) = g.left ((torsor R').X.hom z) :=
    congrArg (fun m : (torsor R').X.left ⟶ (family X T).left => m z) hp
  have ea : proj (X := X) K U ((arrow R').left z) = π₁ ((arrow R).left (p z)) :=
    congrArg (fun m : (torsor R').X.left ⟶ K.X.left => m z) ha
  have eg : π₂ (g.left ((torsor R').X.hom z)) =
      f.left (param (X := X) U ((torsor R').X.hom z)) :=
    congrArg (fun m : (family X U).left ⟶ T.left => m ((torsor R').X.hom z)) hg
  have e := (D.in_locus (arrow R) _).mp (D.code_fits h R) (p z) v
    (by rw [ep, over_apply g]; exact hv)
  rw [ep, eg] at e
  unfold val
  rw [ea]
  exact e

lemma val_code (R : picardKernelFiber X i T) {W : Over (family X T).left}
    (p : W ⟶ (torsor R).X) (z : W.left) (v : D.bad)
    (hv : (family X T).hom (W.hom z) = v.val) :
    D.val (p ≫ arrow R) z v = D.code h R (π₂ (W.hom z)) v := by
  rw [← over_apply p z] at hv ⊢
  exact (D.in_locus (arrow R) _).mp (D.code_fits h R) (p.left z) v hv

/-- The constant group scheme of tuples of exceptional components. -/
def group : CommGroupScheme (Spec (.of k)) where
  toGrp := ConstantFinite.group (Spec (.of k)) D.M
  comm := (isCommMonObj_iff_isMulCommutative _).2 fun W =>
    { is_comm := ⟨fun x y => by
        let e := ConstantFinite.sectionMulEquiv (T := W) (G := D.M)
        obtain ⟨a, rfl⟩ := e.surjective x
        obtain ⟨b, rfl⟩ := e.surjective y
        rw [← map_mul, ← map_mul, mul_comm]⟩ }

def codeEquiv (h : NeutralInclusion i) (T : Over (Spec (.of k))) :
    (picardKernel X i).obj (op T) ≃ LocallyConstant T.left D.M :=
  Equiv.ofBijective (Quotient.lift (D.code h (T := T))
    (fun R S e => (D.code_eq_iff h R S).mpr e)) (by
      constructor
      · intro q r
        refine Quotient.inductionOn₂ q r fun R S e => ?_
        exact Quotient.sound ((D.code_eq_iff h R S).mp e)
      · intro d
        obtain ⟨R, e⟩ := D.code_surjective h d
        exact ⟨Quotient.mk _ R, e⟩)

def represents (h : NeutralInclusion i) :
    picardKernel X i ≅ (schemeYoneda (Spec (.of k))).obj D.group.X :=
  NatIso.ofComponents (fun V =>
    (((D.codeEquiv h V.unop).trans ConstantFinite.sectionEquiv).trans
      Equiv.ulift.symm).toIso) (by
    intro U V f
    apply ConcreteCategory.hom_ext
    intro q
    refine Quotient.inductionOn q fun R => ?_
    let _ := kernelAction X i
    have e := D.code_restrict h f.unop R
    exact congrArg ULift.up ((congrArg (ConstantFinite.sectionOf (T := V.unop)) e).trans
      (ConstantFinite.comp_sectionOf f.unop (D.code h R)).symm))

variable [IrreducibleSpace X.left] [NoetherianSpace X.left]

/-- Multiplication lifts to the open reduction with the product label and
therefore factors through the contracted product. -/
lemma product (R S : picardKernelFiber X i T) :
    ∃ Q : picardKernelFiber X i T, IsKernelProduct X i R S Q ∧
      D.code h Q = D.code h R * D.code h S := by
  let _ := kernelAction X i
  let _ := TwistBaseChange.action (family X T).hom J.toGrp K.X
  let _ := translation (X := X) i T
  have : IsAffineHom (Jₜ).toGrp.X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback J.X.hom (family X T).hom) h.affine
  obtain ⟨B⟩ := ContractedProduct.nonempty twistedTorsorStatement (torsor R) (torsor S)
  obtain ⟨Q, ho, hr⟩ := D.model h (D.code h R * D.code h S)
  refine ⟨Q, ?_, D.code_eq h Q hr.subset⟩
  change IsOpenImmersion (arrow Q).left at ho
  change Set.range (arrow Q).left = _ at hr
  have : Mono (arrow Q) := Over.mono_of_mono_left _
  let a {W : Over (family X T).left} (p : W ⟶ (torsor R).X) (s : W ⟶ (torsor S).X) :
      W ⟶ (torsor Q).X :=
    liftOver (arrow Q) ((p ≫ arrow R) * (s ≫ arrow S)) (by
      rw [hr]
      apply (D.in_locus _ _).mpr
      intro z v hv
      rw [D.val_mul _ _ z v hv, D.val_code h R p z v hv, D.val_code h S s z v hv]
      rfl)
  have fac {W : Over (family X T).left} (p : W ⟶ (torsor R).X) (s : W ⟶ (torsor S).X) :
      a p s ≫ arrow Q = (p ≫ arrow R) * (s ≫ arrow S) := liftOver_fac _ _ _
  obtain ⟨b, hb, _⟩ := B.existsUnique_hom (torsor Q) a (by
      intro W U t p s
      apply (cancel_mono (arrow Q)).mp
      rw [Category.assoc, fac, fac, MonObj.comp_mul, Category.assoc, Category.assoc])
    (by
      intro W g p s
      apply (cancel_mono (arrow Q)).mp
      rw [fac, equiv Q, fac, equiv R, translate, translate, mul_assoc])
    (by
      intro W g p s
      apply (cancel_mono (arrow Q)).mp
      rw [fac, equiv Q, fac, equiv S, translate, translate, mul_left_comm])
  refine ⟨B, b, ?_⟩
  intro W p s
  have e := (congrArg (· ≫ arrow Q) (hb p s)).trans (fac p s)
  rw [Category.assoc, Category.assoc] at e
  exact e

def representation (h : NeutralInclusion i) : PicardKernelRepresentation X i where
  group := D.group
  affine := by
    change IsAffineHom (ConstantFinite.group (Spec (.of k)) D.M).X.hom
    infer_instance
  finiteType := by
    change LocallyOfFiniteType (ConstantFinite.group (Spec (.of k)) D.M).X.hom
    infer_instance
  represents := D.represents h
  thin _ := D.thin h
  product T R S := by
    obtain ⟨Q, hp, he⟩ := D.product h R S
    exact ⟨Q, hp, (congrArg (ConstantFinite.sectionOf (T := T)) he).trans
      (ConstantFinite.sectionOf_mul _ _)⟩

lemma finite_etale :
    IsFinite (D.representation h).group.X.hom ∧ Etale (D.representation h).group.X.hom :=
  ⟨ConstantFinite.group_finite _ D.M, ConstantFinite.group_etale _ D.M⟩

end Support
end NeutralKernel

/-- The kernel for the inclusion of the relative identity component is
represented by a finite étale commutative group scheme (Ngô, Lemma 4.10.2). -/
theorem neutralKernel : NeutralKernelStatement.{u} := by
  intro k _ _ X _ _ _ J K _ _ i h
  obtain ⟨U, hU, hc⟩ := h.connected
  let D : NeutralKernel.Support (X := X) K :=
    { bad := (U : Set X.left)ᶜ
      fin := U.isOpen.finite_compl_of_topologicalKrullDim_le_one h.dim hU
      closed := fun v => U.isOpen.isClosed_singleton_of_mem_compl h.dim hU v.property
      good := fun x hx => hc x (Set.notMem_compl_iff.mp hx) }
  exact ⟨D.representation h, D.finite_etale h⟩

end Langlands.Ngo.Hitchin
