import Langlands.Endoscopy.LieKernel.Cartans
import Langlands.Endoscopy.Weighted.RationalLieStabilizer
import Langlands.GroupScheme.Rational.MaximalTorusRationalConjugacyFinitenessProof
import Langlands.GroupScheme.Rational.NumberFieldQuadraticAnisotropicToralKernelReduction
import Langlands.GroupScheme.Rational.PointContainmentFromDensity
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Torus.Geometry
import Langlands.Geometry.Building.SplitTorusNormalizerBaseChange

/-! # Rational Cartan classes and finite rational Weyl groups: proof -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.RationalLie
open Langlands.QuotientIntegration
open scoped _root_.CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
  Langlands.Endoscopy.Weighted.RationalLie Langlands.Endoscopy.LieKernel.Instances

universe u

namespace Langlands.Endoscopy.LieKernel.CartansProof

set_option backward.isDefEq.respectTransparency false

section General

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]

/-- The stabilizer of `x` is the group of rational points of any representative of
its Lie-element centralizer. -/
theorem torus_eq_range {x : Space G} {H : GroupScheme (Spec (CommRingCat.of F))} {t : H ⟶ G}
    (ht : (Lie.elementCentralizer G x.toMul).IsRepresentedBy t) :
    torus G x = (SubgroupFunctor.range t).carrier (Over.mk (𝟙 _)) := by
  rw [torus, stabilizer_eq_elementCentralizer G x, ht.2]

omit [IsAffineHom G.X.hom] in
/-- On rational points the inner automorphism of `g` is conjugation by `g`. -/
theorem comp_innerIso (g z : rationalPoints G) :
    z ≫ (G.innerIso g).hom.hom.hom = g * z * g⁻¹ := by
  rw [comp_innerIso_hom, constantPoint_self]

/-- Rationally conjugate representatives of two Lie-element centralizers give a
rational conjugation of the stabilizers. -/
theorem sendsTorus_of_subgroupConjugate {x y : Space G}
    {H H' : GroupScheme (Spec (CommRingCat.of F))} {t : H ⟶ G} {t' : H' ⟶ G}
    (hx : (Lie.elementCentralizer G x.toMul).IsRepresentedBy t)
    (hy : (Lie.elementCentralizer G y.toMul).IsRepresentedBy t')
    (h : SubgroupConjugate t t') : ∃ g, SendsTorus G x y g := by
  obtain ⟨g, e, he⟩ := h
  have hr : SubgroupFunctor.range (t ≫ (G.innerIso g).hom) = SubgroupFunctor.range t' := by
    rw [he, SubgroupFunctor.range_iso_comp]
  refine ⟨g, fun z => ?_⟩
  rw [torus_eq_range hx, torus_eq_range hy, ← hr, SubgroupFunctor.mem_range,
    SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s, by rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso]⟩
  · rintro ⟨s, hs⟩
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso] at hs
    exact ⟨s, mul_left_cancel (mul_right_cancel hs)⟩

omit [IsAffineHom G.X.hom] in
/-- Extension of scalars is injective on the quotient of normalizer points by centralizer
points: base change along a field extension is faithful. -/
theorem relativeWeylGroupFieldExtend_injective (K : Type u) [Field K] [Algebra F K]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (t : S.toGrp ⟶ G) :
    Function.Injective (relativeWeylGroupFieldExtend (K := K) t) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  rw [relativeWeylGroupFieldExtend_mk, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
    normalizerPointsFieldExtend_coe, mem_centralizerPoints,
    rationalExtend_eq_baseChangeBasePoint] at hw
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, mem_centralizerPoints]
  apply QuadraticAnisotropicToralKernel.baseChange_map_injective (L := K)
  rw [Functor.map_comp, baseChange_innerIso_hom]
  exact hw

omit [IsAffineHom G.X.hom] in
/-- The quotient of normalizer points by centralizer points of a maximal torus of a
connected reductive group over a field is finite: it embeds into the geometric Weyl group. -/
theorem finite_relativeWeylGroup (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {t : S.toGrp ⟶ G} (ht : IsMaximalTorus t) :
    Finite (relativeWeylGroup t) := by
  have := finite_geometricWeylGroup F (AlgebraicClosure F) t hG ht
  exact Finite.of_injective _ (relativeWeylGroupFieldExtend_injective (AlgebraicClosure F) t)

end General

section Local

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [LocallyOfFiniteType G.X.hom] in
/-- A rational point normalizing the rational points of a maximal torus normalizes
the torus itself. The rational points of the torus are Zariski dense. -/
theorem mem_normalizerPoints {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {t : S.toGrp ⟶ G} (ht : IsMaximalTorus t) {n : rationalPoints G}
    (hn : n ∈ Subgroup.normalizer
      ((SubgroupFunctor.range t).carrier (Over.mk (𝟙 _)) : Set (rationalPoints G))) :
    n ∈ normalizerPoints t := by
  have : Smooth S.toGrp.X.hom := ht.1.smooth
  have : ConnectedSpace S.toGrp.X.left := ht.1.connectedSpace
  have : IsClosedImmersion t.hom.hom.left := ht.2.1
  have : IsAffineHom S.toGrp.X.hom := by
    rw [← t.hom.hom.w]
    infer_instance
  let T := (SubgroupFunctor.range t).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))
  have hconj (g : rationalPoints G) (hg : g ∈ Subgroup.normalizer (T : Set (rationalPoints G))) :
      SubgroupFunctor.range (t ≫ (G.innerIso g).hom) ≤ SubgroupFunctor.range t := by
    apply SubgroupFunctor.range_le_of_localField_points ht.2.1
    intro z hz
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hz
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso]
    exact (Subgroup.mem_normalizer_iff.mp hg _).mp (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
  apply torusNormalizer_le_normalizerPoints t
  intro V a z hz
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hz
  have h (w : rationalPoints G) (hw : w ∈ Subgroup.normalizer (T : Set (rationalPoints G))) :
      (a ≫ w) * (y ≫ t.hom.hom) * (a ≫ w)⁻¹ ∈ (SubgroupFunctor.range t).carrier V := by
    rw [comp_eq_constantPoint, ← comp_innerIso_hom, Category.assoc, ← Grp.comp_hom_hom]
    exact hconj w hw V (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
  refine ⟨h n hn, ?_⟩
  have hi := h n⁻¹ (Subgroup.inv_mem _ hn)
  rwa [GrpObj.comp_inv, inv_inv] at hi

omit [LocallyOfFiniteType G.X.hom] in
/-- The rational points of a maximal torus have finite index in their normalizer in
`G(F)`: the normalizer maps into the finite quotient of normalizer points by centralizer
points, and a point centralizing the torus lies in it. -/
theorem finite_weyl (hG : IsConnectedReductive G) {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {t : S.toGrp ⟶ G} (ht : IsMaximalTorus t) :
    Finite (LeftQuotient (((SubgroupFunctor.range t).carrier (Over.mk (𝟙 _))).subgroupOf
      (Subgroup.normalizer
        ((SubgroupFunctor.range t).carrier (Over.mk (𝟙 _)) : Set (rationalPoints G))))) := by
  have := finite_relativeWeylGroup hG ht
  let T := (SubgroupFunctor.range t).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))
  let N := Subgroup.normalizer (T : Set (rationalPoints G))
  let f : N → relativeWeylGroup t := fun n => QuotientGroup.mk ⟨n.val, mem_normalizerPoints ht n.2⟩
  have hker (n m : N) (hnm : f n = f m) : (n.val⁻¹ * m.val : rationalPoints G) ∈ T := by
    have h := QuotientGroup.eq.mp hnm
    rw [Subgroup.mem_subgroupOf] at h
    have hz := centralizerPoints_le_torusCentralizer t h
    rw [maximalTorusCentralizer F G hG S t ht] at hz
    exact hz
  refine Finite.of_injective (fun q : LeftQuotient (T.subgroupOf N) => f q.out) ?_
  intro q q' hqq
  rw [← Quotient.out_eq q, ← Quotient.out_eq q']
  apply Quotient.sound
  change QuotientGroup.rightRel _ _ _
  rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf]
  have hk := hker q.out q'.out hqq
  have hm := (Subgroup.mem_normalizer_iff.mp q.out.2 _).mp hk
  convert hm using 1
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]

/-- Rational conjugacy of stabilizers, as a relation on regular points. -/
def cartanSetoid (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] : Setoid {x : Space G // Regular G x} where
  r x y := ∃ g, SendsTorus G x.val y.val g
  iseqv := {
    refl := fun _ => ⟨1, fun z => by simp only [one_mul, inv_one, mul_one]⟩
    symm := fun {_ _} ⟨g, hg⟩ => ⟨g⁻¹, fun z => by
      rw [inv_inv, hg]
      simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]⟩
    trans := fun {_ _ _} ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, fun z => by
      rw [hg, hh]
      simp only [mul_inv_rev, mul_assoc]⟩ }

/-- Finitely many rational conjugacy classes of regular stabilizers. -/
theorem finite_cartanQuotient [CharZero F] (hG : IsConnectedReductive G) :
    Finite (Quotient (cartanSetoid G)) := by
  obtain ⟨n, T, j, -, hj⟩ := maximalTorusRationalConjugacyFiniteness F G hG
  have hc (x : {x : Space G // Regular G x}) : ∃ a : Fin n,
      ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (t : S.toGrp ⟶ G),
        (Lie.elementCentralizer G x.val.toMul).IsRepresentedBy t ∧ SubgroupConjugate t (j a) := by
    obtain ⟨-, S, t, ht, hrep⟩ := x.2
    obtain ⟨a, ha⟩ := hj S t ht
    exact ⟨a, S, t, hrep, ha⟩
  choose c hc using hc
  refine Finite.of_injective (fun q : Quotient (cartanSetoid G) => c q.out) ?_
  intro q q' hqq
  rw [← Quotient.out_eq q, ← Quotient.out_eq q']
  apply Quotient.sound
  obtain ⟨S, t, hrep, ha⟩ := hc q.out
  obtain ⟨S', t', hrep', ha'⟩ := hc q'.out
  have hqq' : c q.out = c q'.out := hqq
  rw [hqq'] at ha
  exact sendsTorus_of_subgroupConjugate hrep hrep' (ha.trans ha'.symm)

/-- A finite transversal of the rational conjugacy classes of regular stabilizers. -/
theorem nonempty_cartans [CharZero F] (hG : IsConnectedReductive G) : Nonempty (Cartans G) := by
  have := finite_cartanQuotient hG
  let e := Finite.equivFin (Quotient (cartanSetoid G))
  refine ⟨{ n := Nat.card (Quotient (cartanSetoid G))
            point := fun i => (e.symm i).out.val
            regular := fun i => (e.symm i).out.2
            covers := ?_
            unique := ?_ }⟩
  · intro x hx
    refine ⟨e (Quotient.mk _ ⟨x, hx⟩), ?_⟩
    rw [Equiv.symm_apply_apply]
    exact Quotient.mk_out (s := cartanSetoid G) ⟨x, hx⟩
  · intro i j g hg
    apply e.symm.injective
    rw [← Quotient.out_eq (e.symm i), ← Quotient.out_eq (e.symm j)]
    exact Quotient.sound ⟨g, hg⟩

end Local

end CartansProof

/-- Regular stabilizers have a finite transversal for rational conjugacy, and each has
finite index in its rational normalizer. -/
theorem cartans : CartansStatement.{u} := by
  intro F _ _ _ _ _ G _ _ hG
  refine ⟨CartansProof.nonempty_cartans hG, fun x hx => ?_⟩
  obtain ⟨-, S, t, ht, hrep⟩ := hx
  rw [weylOrder, CartansProof.torus_eq_range hrep]
  have := CartansProof.finite_weyl hG ht
  have : Nonempty (LeftQuotient (((SubgroupFunctor.range t).carrier (Over.mk (𝟙 _))).subgroupOf
      (Subgroup.normalizer
        ((SubgroupFunctor.range t).carrier (Over.mk (𝟙 _)) : Set (rationalPoints G))))) :=
    ⟨Quotient.mk _ 1⟩
  exact Nat.card_pos

end Langlands.Endoscopy.LieKernel
