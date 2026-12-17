import Langlands.Ngo.Hitchin.NeutralKernel
import Langlands.GroupScheme.ComponentPointQuotient
import Langlands.GroupScheme.ConstantFiniteSections

/-! # Components at the exceptional fibres of a neutral inclusion -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.IdentityComponent Langlands.GroupScheme.RelativeIdentityComponent

namespace Langlands.Ngo.Hitchin.NeutralKernel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] [IsAlgClosed k]

section Field

variable (G : GroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom]

private def comp (x : G.X.left) := (componentPointQuotientEquiv G).symm (.mk x)

private lemma comp_rat (x : rationalPoints G) :
    comp G (x.left (basePoint k)) = componentPointProjection G x :=
  (componentPointQuotientEquiv G).symm_apply_apply (componentPointProjection G x)

private lemma comp_mul {T : Over (Spec (.of k))} (a b : T ⟶ G.X) (t : T.left) :
    comp G ((a * b).left t) = comp G (a.left t) * comp G (b.left t) := by
  let Z := G.X ⊗ G.X
  have : LocallyOfFiniteType Z.hom := by
    change LocallyOfFiniteType (pullback.fst G.X.hom G.X.hom ≫ G.X.hom)
    infer_instance
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  let c : _root_.ConnectedComponents Z.left := .mk ((lift a b).left t)
  let x := Langlands.AlgebraicGeometry.ComponentConstant.representative Z c
  have hx : _root_.ConnectedComponents.mk (x.left (basePoint k)) = c := by
    exact Langlands.AlgebraicGeometry.ComponentConstant.sectionComponent_representative Z c
  have eq (f : Z ⟶ G.X) : comp G ((lift a b ≫ f).left t) =
      componentPointProjection G (x ≫ f) := by
    rw [← comp_rat]
    exact congrArg (componentPointQuotientEquiv G).symm
      (congrArg f.left.continuous.connectedComponentsMap hx.symm)
  have e := eq (fst G.X G.X * snd G.X G.X)
  rw [MonObj.comp_mul, lift_fst, lift_snd, MonObj.comp_mul, map_mul, ← eq, ← eq,
    lift_fst, lift_snd] at e
  exact e

end Field

variable (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]

lemma closed_residue (x : X.left) (hx : IsClosed ({x} : Set X.left)) :
    IsAlgClosed (X.left.residueField x) ∧ IsIso (X.left.fromSpecResidueField x ≫ X.hom) := by
  have : IsClosedImmersion (X.left.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.1 hx
  have hfin : IsFinite (X.left.fromSpecResidueField x ≫ X.hom) := by
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.left.fromSpecResidueField x ≫ X.hom)
  rw [← hφ, IsFinite.SpecMap_iff] at hfin
  let : Algebra k (X.left.residueField x) := φ.hom.toAlgebra
  have : Module.Finite k (X.left.residueField x) := hfin
  have hb : Function.Bijective φ.hom := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr hb
  rw [← hφ]
  exact ⟨IsAlgClosed.of_ringEquiv k _ (RingEquiv.ofBijective φ.hom hb), inferInstance⟩

variable {X} {J K : CommGroupScheme X.left} {i : J ⟶ K}
  [IsAffineHom K.X.hom] [Smooth K.X.hom]

/-- A finite complement of a connected-fibre open. -/
structure Support (K : CommGroupScheme X.left) where
  bad : Set X.left
  fin : bad.Finite
  closed : ∀ v : bad, IsClosed ({v.val} : Set X.left)
  good : ∀ x ∉ bad, ConnectedSpace (residueFiber K.toGrp x).X.left

namespace Support

variable (D : Support (X := X) K)

instance : Finite D.bad := D.fin

abbrev F (v : D.bad) := residueFiber K.toGrp v.val

instance (v : D.bad) : IsAlgClosed (X.left.residueField v.val) :=
  (closed_residue X v.val (D.closed v)).1

instance lft (v : D.bad) : LocallyOfFiniteType (D.F v).X.hom := by
  change LocallyOfFiniteType (pullback.snd K.X.hom (X.left.fromSpecResidueField v.val))
  infer_instance

instance (v : D.bad) : IsAffineHom (D.F v).X.hom := by
  change IsAffineHom (pullback.snd K.X.hom (X.left.fromSpecResidueField v.val))
  infer_instance

abbrev C (v : D.bad) := ComponentPointQuotient (D.F v)

instance (v : D.bad) : CommGroup (D.C v) where
  mul_comm x y := by
    obtain ⟨a, rfl⟩ := componentPointProjection_surjective (D.F v) x
    obtain ⟨b, rfl⟩ := componentPointProjection_surjective (D.F v) y
    have : IsCommMonObj (D.F v).X :=
      inferInstanceAs (IsCommMonObj ((CommGroupScheme.baseChange
        (X.left.fromSpecResidueField v.val)).obj K).X)
    rw [← map_mul, ← map_mul, mul_comm a b]

abbrev M := ∀ v : D.bad, D.C v

open Classical in
def label (v : D.bad) (p : K.X.left) : D.C v :=
  if e : K.X.hom p = v.val then
    comp (k := X.left.residueField v.val) (D.F v) ((K.X.hom.fiberHomeo v.val).symm ⟨p,e⟩)
  else 1

omit [IsAffineHom K.X.hom] in
lemma label_fiber (v : D.bad) (z : (D.F v).X.left) :
    D.label v (K.X.hom.fiberι v.val z) = comp (k := X.left.residueField v.val) (D.F v) z := by
  have e : K.X.hom (K.X.hom.fiberι v.val z) = v.val := (K.X.hom.fiberHomeo v.val z).2
  rw [label, dite_eq_left e]
  exact congrArg _ ((K.X.hom.fiberHomeo v.val).symm_apply_apply z)

omit [IsAffineHom K.X.hom] in
lemma label_closed (v : D.bad) (d : D.C v) :
    IsClosed {p : K.X.left | K.X.hom p = v.val ∧ D.label v p = d} := by
  have : IsClosedImmersion (X.left.fromSpecResidueField v.val) :=
    isClosed_singleton_iff_isClosedImmersion.1 (D.closed v)
  have : IsClosedImmersion (K.X.hom.fiberι v.val) := by
    unfold Scheme.Hom.fiberι
    infer_instance
  obtain ⟨a, rfl⟩ := componentPointProjection_surjective (D.F v) d
  let q := a.left (basePoint (X.left.residueField v.val))
  convert (K.X.hom.fiberι v.val).isClosedEmbedding.isClosedMap _
    (isClosed_connectedComponent (x := q)) using 1
  ext p
  by_cases e : K.X.hom p = v.val
  · obtain ⟨z, rfl⟩ : p ∈ Set.range (K.X.hom.fiberι v.val) := by
      rw [Scheme.Hom.range_fiberι]; exact e
    rw [Set.mem_ofPred_eq, and_iff_right e, label_fiber]
    have eq : comp (k := X.left.residueField v.val) (D.F v) z =
        componentPointProjection (D.F v) a ↔ z ∈ connectedComponent q := by
      rw [← _root_.ConnectedComponents.coe_eq_coe']
      exact (componentPointQuotientEquiv (k := X.left.residueField v.val) (D.F v)).symm_apply_eq
    rw [eq]
    exact ⟨Set.mem_image_of_mem _, fun ⟨w, hw, he⟩ =>
      (K.X.hom.fiberι v.val).isEmbedding.injective he ▸ hw⟩
  · simp only [Set.mem_ofPred_eq, e, false_and, false_iff]
    rintro ⟨z, _, rfl⟩
    exact e (K.X.hom.fiberHomeo v.val z).2

omit [IsAffineHom K.X.hom]

lemma label_mul (v : D.bad) {W : Over X.left} (a b : W ⟶ K.X) (t : W.left)
    (ht : W.hom t = v.val) :
    D.label v ((a * b).left t) = D.label v (a.left t) * D.label v (b.left t) := by
  let w := (W.hom.fiberHomeo v.val).symm ⟨t, ht⟩
  have e (f : W ⟶ K.X) : D.label v (f.left t) =
      comp (k := X.left.residueField v.val) (D.F v) ((residueFiberPoint K.toGrp f v.val).left w) := by
    rw [← label_fiber]
    have hw : W.hom.fiberι v.val w = t := W.hom.fiberι_fiberHomeo_symm _ _
    have he : (residueFiberPoint K.toGrp f v.val).left ≫ K.X.hom.fiberι v.val =
        W.hom.fiberι v.val ≫ f.left := pullback.lift_fst ..
    apply congrArg (D.label v)
    exact (congrArg f.left hw).symm.trans (congrArg (fun m : W.hom.fiber v.val ⟶ K.X.left => m w) he.symm)
  rw [e, e, e]
  unfold residueFiberPoint
  rw [Functor.map_mul]
  exact comp_mul (k := X.left.residueField v.val) (D.F v) _ _ _

lemma label_iff (h : NeutralInclusion i) (p : K.X.left) :
    p ∈ Set.range (CommGroupScheme.groupHom i).hom.hom.left ↔
      ∀ v : D.bad, K.X.hom p = v.val → D.label v p = 1 := by
  by_cases hp : K.X.hom p ∈ D.bad
  · let v : D.bad := ⟨_, hp⟩
    have iff : (∀ w : D.bad, K.X.hom p = w.val → D.label w p = 1) ↔ D.label v p = 1 := by
      refine ⟨fun e => e v rfl, fun e w hw => ?_⟩
      have : v = w := Subtype.ext hw
      exact this ▸ e
    rw [iff]
    have hpv : K.X.hom p = v.val := rfl
    let z := (K.X.hom.fiberHomeo v.val).symm ⟨p, hpv⟩
    have hz : K.X.hom.fiberι v.val z = p := K.X.hom.fiberι_fiberHomeo_symm _ _
    rw [← hz, D.label_fiber]
    change z ∈ K.X.hom.fiberι v.val ⁻¹' Set.range (CommGroupScheme.groupHom i).hom.hom.left ↔ _
    rw [preimage_range_inclusion_eq_identitySet K.toGrp _ h.neutral]
    change z ∈ connectedComponent (identityPoint (D.F v)) ↔ _
    rw [← _root_.ConnectedComponents.coe_eq_coe']
    have := D.lft v
    have := (closed_residue X v.val (D.closed v)).1
    have e : comp (k := X.left.residueField v.val) (D.F v) z =
        componentPointProjection (D.F v) 1 ↔ _root_.ConnectedComponents.mk z =
        _root_.ConnectedComponents.mk (identityPoint (D.F v)) :=
      (componentPointQuotientEquiv (k := X.left.residueField v.val) (D.F v)).symm_apply_eq
    rw [map_one] at e
    exact e.symm
  · have : ConnectedSpace (K.X.hom.fiber (K.X.hom p)) := D.good _ hp
    have he := preimage_range_inclusion_eq_identitySet K.toGrp _ h.neutral (K.X.hom p)
    have hp' : K.X.hom.asFiber p ∈ K.X.hom.fiberι _ ⁻¹' Set.range
        (CommGroupScheme.groupHom i).hom.hom.left := by
      rw [he]
      change _ ∈ connectedComponent _
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial
    rw [Set.mem_preimage, Scheme.Hom.fiberι_asFiber] at hp'
    exact iff_of_true hp' fun w hw => (hp (hw.symm ▸ w.property)).elim

lemma hit (x : X.left) (d : D.M) :
    ∃ p : K.X.left, K.X.hom p = x ∧ ∀ v : D.bad, x = v.val → D.label v p = d v := by
  by_cases hx : x ∈ D.bad
  · let v : D.bad := ⟨x,hx⟩
    obtain ⟨a, ha⟩ := componentPointProjection_surjective (D.F v) (d v)
    let z := a.left (basePoint (X.left.residueField v.val))
    refine ⟨K.X.hom.fiberι v.val z, (K.X.hom.fiberHomeo v.val z).2, ?_⟩
    intro w hw
    have : v = w := Subtype.ext hw
    subst w
    rw [label_fiber]
    have := D.lft v
    have := (closed_residue X v.val (D.closed v)).1
    exact (comp_rat (k := X.left.residueField v.val) (D.F v) a).trans ha
  · let u : Over.mk (𝟙 X.left) ⟶ K.X := 1
    exact ⟨u.left x, congrArg (fun f : X.left ⟶ X.left => f x) (Over.w u),
      fun w hw => (hx (hw.symm ▸ w.property)).elim⟩

/-- Projection to the parameter scheme. -/
abbrev param (T : Over (Spec (.of k))) : (family X T).left ⟶ T.left :=
  pullback.fst T.hom X.hom

omit [Smooth K.X.hom] in
lemma atPoint (v : D.bad) (T : Over (Spec (.of k))) :
    ∃ σ : T.left ⟶ (family X T).left,
      (∀ t, (family X T).hom (σ t) = v.val) ∧
      (∀ y, (family X T).hom y = v.val → σ (param (X := X) T y) = y) ∧
      (∀ t, param (X := X) T (σ t) = t) := by
  have := (closed_residue X v.val (D.closed v)).2
  let j := (family X T).hom.fiberι v.val
  let r := j ≫ param (X := X) T
  have : IsIso r := ((IsPullback.of_hasPullback (family X T).hom
    (X.left.fromSpecResidueField v.val)).paste_horiz
      (IsPullback.of_hasPullback T.hom X.hom)).isIso_fst_of_isIso
  refine ⟨inv r ≫ j, fun t => ((family X T).hom.fiberHomeo v.val (inv r t)).2, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, rfl⟩ : y ∈ Set.range j := by rw [Scheme.Hom.range_fiberι]; exact hy
    change j (inv r (r z)) = j z
    apply congrArg j
    rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
    rfl
  · intro t
    change r (inv r t) = t
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl

end Support
end Langlands.Ngo.Hitchin.NeutralKernel
