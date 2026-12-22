import Langlands.Stabilization.Elliptic.RegularTransfer
import Langlands.Stabilization.Elliptic.RegularPairUniqueness
import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.FiniteOrderStableTorusReduction

/-! # Uniqueness of the regular pair attached to an endoscopic class -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.MonoidalCategory
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F]
local notation "K" => AlgebraicClosure F

/-- Dual pullback along a composite is the composite of the dual pullbacks. -/
theorem dualPullback_comp {G H J : GroupScheme (Spec (CommRingCat.of F))}
    (a : Choice F G) (b : Choice F H) (c : Choice F J)
    (φ : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ⟶
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus)
    (ψ : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ⟶
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)
    (z : TorusDualPoints c) :
    dualPullback a b φ (dualPullback b c ψ z) = dualPullback a c (φ ≫ ψ) z := by
  refine MonoidHom.ext fun v => ?_
  change z (Multiplicative.ofAdd ((Multiplicative.toAdd v ≫ φ) ≫ ψ)) =
    z (Multiplicative.ofAdd (Multiplicative.toAdd v ≫ φ ≫ ψ))
  rw [Category.assoc]

/-- Dual pullback along the identity is the identity. -/
theorem dualPullback_id {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)
    (z : TorusDualPoints a) : dualPullback a a (𝟙 _) z = z := by
  refine MonoidHom.ext fun v => ?_
  change z (Multiplicative.ofAdd (Multiplicative.toAdd v ≫ 𝟙 _)) = z v
  rw [Category.comp_id]
  rfl

section Unique

variable [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
variable (M : DualModel F G L) (A : EllipticTriple F L)

/-- Two admissible isomorphisms out of the same endoscopic torus give dual embeddings
conjugate by the quotient of their two conjugators. -/
theorem admissibleVia_conj {b : Choice F A.H} {a a' : Choice F G}
    {f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus}
    {f' : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a'.torus}
    {x x' : ComplexGL L.n} (h : AdmissibleVia M A b a f x) (h' : AdmissibleVia M A b a' f' x')
    (v : TorusDualPoints a') :
    x * x'⁻¹ * M.embed a' v * (x * x'⁻¹)⁻¹ =
      M.embed a (dualPullback a a' (f.symm ≪≫ f').hom v) := by
  have hc : f.hom ≫ (f.symm ≪≫ f').hom = f'.hom := by simp
  have e₁ : x * A.model.embed b (dualPullback b a' f'.hom v) * x⁻¹ =
      M.embed a (dualPullback a a' (f.symm ≪≫ f').hom v) := by
    rw [← hc, ← dualPullback_comp]
    exact h.2 _
  have e₂ : x' * A.model.embed b (dualPullback b a' f'.hom v) * x'⁻¹ = M.embed a' v := h'.2 v
  rw [← e₁, ← e₂]
  group

/-- The comparison condition of the dual model turns two admissible isomorphisms into
a geometric conjugation of the two ambient tori. -/
theorem exists_isConjugationComparison {b : Choice F A.H} {a a' : Choice F G}
    {f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus}
    {f' : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a'.torus}
    {x x' : ComplexGL L.n} (h : AdmissibleVia M A b a f x) (h' : AdmissibleVia M A b a' f' x') :
    ∃ g, a.IsConjugationComparison K a' g (f.symm ≪≫ f') :=
  (M.compare a a' (f.symm ≪≫ f')).mpr
    ⟨x * x'⁻¹, mul_mem h.1 (inv_mem h'.1), fun v => admissibleVia_conj M A h h' v⟩

omit [NumberField F] in
/-- Two elements of the dual group conjugating the same family into the dual torus differ by
an element of that torus, so they conjugate a fixed element `s` to the same torus point. -/
theorem eq_of_conj_s (M : DualModel F G L) {a : Choice F G} {x₁ x₂ s : ComplexGL L.n}
    (hx₁ : x₁ ∈ L.dual) (hx₂ : x₂ ∈ L.dual) (w : TorusDualPoints a → ComplexGL L.n)
    (h₁ : ∀ z, x₁ * w z * x₁⁻¹ = M.embed a z) (h₂ : ∀ z, x₂ * w z * x₂⁻¹ = M.embed a z)
    {u₁ u₂ : TorusDualPoints a} (hu₁ : x₁ * s * x₁⁻¹ = M.embed a u₁)
    (hu₂ : x₂ * s * x₂⁻¹ = M.embed a u₂) : u₁ = u₂ := by
  have hy : x₂ * x₁⁻¹ ∈ L.dual ⊓
      Subgroup.centralizer ((M.embed a).range : Set (ComplexGL L.n)) := by
    refine Subgroup.mem_inf.mpr ⟨L.dual.mul_mem hx₂ (L.dual.inv_mem hx₁),
      Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨z, rfl⟩
    conv_lhs => rw [← h₂ z]
    conv_rhs => rw [← h₁ z]
    group
  rw [(M.isDual a).2.2.2.1] at hy
  obtain ⟨v, hv⟩ := hy
  apply (M.isDual a).1
  rw [← hu₂, ← hu₁]
  have e : x₂ * s * x₂⁻¹ = (x₂ * x₁⁻¹) * (x₁ * s * x₁⁻¹) * (x₂ * x₁⁻¹)⁻¹ := by group
  rw [e, hu₁, ← hv, ← map_inv, ← map_mul, ← map_mul, mul_comm v]
  exact congrArg (M.embed a) (mul_inv_cancel_right u₁ v).symm

end Unique

section Points

variable {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- A conjugation comparison between rational tori matched by rational isomorphisms
with a common source conjugates the two base-changed elements. -/
theorem conj_baseChange_element (b : StrongRepresentative F H) (a a' : StrongRepresentative F G)
    (f : b.a.torus ≅ a.a.torus) (f' : b.a.torus ≅ a'.a.torus)
    (hf : rationalPoints.map (CommGroupScheme.groupHom f.hom) b.t = a.t)
    (hf' : rationalPoints.map (CommGroupScheme.groupHom f'.hom) b.t = a'.t)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hg : a.a.IsConjugationComparison K a'.a g
      (((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f).symm ≪≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f')) :
    g * baseChangeSectionHom (algebraBaseMap F K) G a.element * g⁻¹ =
      baseChangeSectionHom (algebraBaseMap F K) G a'.element := by
  have hmap : (GroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.groupHom f.hom) ≫
      CommGroupScheme.groupHom (((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f).symm ≪≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f').hom =
      (GroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.groupHom f'.hom) := by
    change CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f.hom ≫
      (((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f).symm ≪≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f').hom) =
      CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f'.hom)
    congr 1
    simp
  have h1 : (GroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.groupHom f.hom ≫ a.a.inclusion) ≫
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso g).hom =
      (GroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.groupHom f'.hom ≫ a'.a.inclusion) := by
    have hg' := hg
    unfold Choice.IsConjugationComparison at hg'
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, hg', ← Category.assoc, hmap]
  have h2 := congrArg (fun φ => baseChangeSectionHom (algebraBaseMap F K) b.a.torus.toGrp b.t ≫ φ.hom.hom) h1
  simp only [Grp.comp_hom_hom, ← Category.assoc] at h2
  rw [← baseChangeSectionHom_naturality, ← baseChangeSectionHom_naturality,
    comp_innerIso_hom, constantPoint_self] at h2
  have ha : b.t ≫ (CommGroupScheme.groupHom f.hom ≫ a.a.inclusion).hom.hom = a.element := by
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact congrArg (fun y => y ≫ a.a.inclusion.hom.hom) hf
  have ha' : b.t ≫ (CommGroupScheme.groupHom f'.hom ≫ a'.a.inclusion).hom.hom = a'.element := by
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact congrArg (fun y => y ≫ a'.a.inclusion.hom.hom) hf'
  rw [ha, ha'] at h2
  exact h2

/-- Base-changed sections and extended sections correspond under the base-point equivalence. -/
theorem baseChangeBasePointsEquiv_baseChangeSectionHom (x : SectionPoints F G) :
    baseChangeBasePointsEquiv (algebraBaseMap F K) G
      (baseChangeSectionHom (algebraBaseMap F K) G x) = extendSection F G K x := by
  rw [baseChangeSectionHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  change (Over.homMk (U := Over.mk (algebraBaseMap F K))
    (V := Over.mk (𝟙 (Spec (CommRingCat.of F)))) (algebraBaseMap F K) (by simp)) ≫ x =
      toUnit _ ≫ x
  congr 1

/-- Conjugacy of base-changed sections gives geometric conjugacy. -/
theorem isConj_extendSection_of_conj (x y : SectionPoints F G)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (h : g * baseChangeSectionHom (algebraBaseMap F K) G x * g⁻¹ =
      baseChangeSectionHom (algebraBaseMap F K) G y) :
    IsConj (extendSection F G K x) (extendSection F G K y) := by
  refine isConj_iff.mpr ⟨baseChangeBasePointsEquiv (algebraBaseMap F K) G g, ?_⟩
  rw [← baseChangeBasePointsEquiv_baseChangeSectionHom,
    ← baseChangeBasePointsEquiv_baseChangeSectionHom, ← h, map_mul, map_mul, map_inv]

/-- Under the base-point equivalence, the restricted section is the base-changed section. -/
theorem baseChangeBasePointsEquiv_symm_toUnit (x : SectionPoints F G) :
    (baseChangeBasePointsEquiv (algebraBaseMap F K) G).symm
      (toUnit (Over.mk (algebraBaseMap F K)) ≫ x) =
      baseChangeSectionHom (algebraBaseMap F K) G x := by
  apply (baseChangeBasePointsEquiv (algebraBaseMap F K) G).injective
  rw [MulEquiv.apply_symm_apply, baseChangeBasePointsEquiv_baseChangeSectionHom]
  rfl

/-- A point of the base-changed group commuting with the base change of a strongly regular
section lies in the base change of its centralizer torus. -/
theorem exists_torus_point_of_commute (r : StrongRepresentative F G)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hg : g * baseChangeSectionHom (algebraBaseMap F K) G r.element =
      baseChangeSectionHom (algebraBaseMap F K) G r.element * g) :
    ∃ τ : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj r.a.torus.toGrp),
      τ ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map r.a.inclusion).hom.hom = g := by
  have hrep := r.centralizer.baseChange (algebraBaseMap F K)
  rw [pointCentralizer_baseChange] at hrep
  change (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).pointCentralizer
    ((baseChangeBasePointsEquiv (algebraBaseMap F K) G).symm
      (toUnit (Over.mk (algebraBaseMap F K)) ≫ r.element))).IsRepresentedBy _ at hrep
  rw [baseChangeBasePointsEquiv_symm_toUnit] at hrep
  have hmem : g ∈ (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).pointCentralizer
      (baseChangeSectionHom (algebraBaseMap F K) G r.element)).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
    rw [mem_pointCentralizer]
    have ht : toUnit (Over.mk (𝟙 (Spec (CommRingCat.of K)))) ≫
        baseChangeSectionHom (algebraBaseMap F K) G r.element =
        baseChangeSectionHom (algebraBaseMap F K) G r.element := by
      have hu : toUnit (Over.mk (𝟙 (Spec (CommRingCat.of K)))) = 𝟙 _ := toUnit_unique _ _
      rw [hu]
      exact Category.id_comp _
    rw [ht]
    exact hg
  rw [← hrep.2, SubgroupFunctor.mem_range] at hmem
  exact hmem

end Points

section Main

variable [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

/-- **Uniqueness in Kottwitz §6.10(b).** Two regular pairs attached to the same endoscopic
class coincide. -/
theorem comesFrom_unique (M : DualModel F G L) (A : EllipticTriple F L)
    (z : EndoscopicClasses M A) {p p' : RegularPair F G}
    (hp : ComesFrom M A z p) (hp' : ComesFrom M A z p') : p = p' := by
  obtain ⟨c, κ⟩ := p
  obtain ⟨c', κ'⟩ := p'
  obtain ⟨f, x, u, hft, hadm, hs, hκ⟩ := hp
  obtain ⟨f', x', u', hft', hadm', hs', hκ'⟩ := hp'
  obtain ⟨g, hg⟩ := exists_isConjugationComparison M A hadm hadm'
  have hpt := conj_baseChange_element z.val.rep c.rep c'.rep f f' hft hft' g hg
  have hcc : c = c' := by
    apply Subtype.ext
    have h1 : c.val = c.rep.stable := c.property.choose_spec.symm
    have h2 : c'.val = c'.rep.stable := c'.property.choose_spec.symm
    rw [h1, h2]
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_extendSection_of_conj _ _ g hpt)
  subst hcc
  have hcomm : g * baseChangeSectionHom (algebraBaseMap F K) G c.rep.element =
      baseChangeSectionHom (algebraBaseMap F K) G c.rep.element * g :=
    mul_inv_eq_iff_eq_mul.mp hpt
  obtain ⟨τ, hτ⟩ := exists_torus_point_of_commute c.rep g hcomm
  have hrep := c.rep.centralizer.baseChange (algebraBaseMap F K)
  -- the conjugation comparison is the identity of the torus
  have hinner : (GroupScheme.baseChange (algebraBaseMap F K)).map c.rep.a.inclusion ≫
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso g).hom =
      (GroupScheme.baseChange (algebraBaseMap F K)).map c.rep.a.inclusion := by
    rw [← hτ, ← innerIso_hom_comp]
    erw [FiniteOrderStableTorusReduction.innerIso_hom_eq_id_of_comm
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.rep.a.torus) τ]
    exact Category.id_comp _
  have hg' := hg
  unfold Choice.IsConjugationComparison at hg'
  rw [hinner] at hg'
  have hmono : Mono ((GroupScheme.baseChange (algebraBaseMap F K)).map
      c.rep.a.inclusion).hom.hom := hrep.1
  have hid : (CommGroupScheme.groupHom
      (((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f).symm ≪≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f').hom).hom.hom = 𝟙 _ := by
    rw [← cancel_mono ((GroupScheme.baseChange (algebraBaseMap F K)).map
      c.rep.a.inclusion).hom.hom, Category.id_comp, ← Grp.comp_hom_hom, ← hg']
  have he : (((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f).symm ≪≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f').hom = 𝟙 _ := by
    have hgrp : CommGroupScheme.groupHom
        (((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f).symm ≪≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f').hom = 𝟙 _ :=
      hom_ext_points fun T y => by rw [hid]; rfl
    exact congrArg Additive.ofMul hgrp
  -- the two admissible isomorphisms agree, so the conjugators differ by a dual torus element
  have hff : ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f').hom =
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f).hom := by
    rw [Iso.trans_hom, Iso.symm_hom] at he
    rw [(Iso.inv_comp_eq _).mp he, Category.comp_id]
  have h₂ : ∀ v, x' * A.model.embed z.val.rep.a (dualPullback z.val.rep.a c.rep.a
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f).hom v) * x'⁻¹ =
        M.embed c.rep.a v := by
    intro v
    have hv : x' * A.model.embed z.val.rep.a (dualPullback z.val.rep.a c.rep.a
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f').hom v) * x'⁻¹ =
          M.embed c.rep.a v := hadm'.2 v
    rwa [hff] at hv
  have huu : u = u' := eq_of_conj_s M hadm.1 hadm'.1 _ (fun v => hadm.2 v) h₂ hs hs'
  subst huu
  have hκκ : κ = κ' := Subtype.ext (Subtype.ext (hκ.symm.trans hκ'))
  rw [hκκ]

end Main

/-- `RegularPairUniquenessStatement` holds. -/
theorem regularPairUniqueness : RegularPairUniquenessStatement :=
  fun M A z _ _ h h' => comesFrom_unique M A z h h'

end Langlands.Stabilization.Elliptic
