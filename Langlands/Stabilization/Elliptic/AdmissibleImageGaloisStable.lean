import Langlands.Stabilization.Elliptic.RationalTransferSteps
import Langlands.Stabilization.Elliptic.StrongRepresentativeDescent
import Langlands.GroupScheme.Reductive.RootDatumGaloisCoroots

/-! # Galois stability of the image of an admissible isomorphism

Galois transport of points along a base change, the Galois conjugate of an isomorphism of
base-changed tori, Galois stability of admissibility, and the proof of
`AdmissibleImageGaloisStableStatement`. -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Galois transport of points is natural for homomorphisms between base changes, with the
Galois conjugate homomorphism on the target. -/
theorem descentBasePoint_comp {S S' : Scheme} (b : S' ⟶ S) (a : S' ⟶ S') (ha : a ≫ b = b)
    {H H' : GroupScheme S}
    (φ : (GroupScheme.baseChange b).obj H ⟶ (GroupScheme.baseChange b).obj H')
    (y : Over.mk (𝟙 S') ⟶ ((GroupScheme.baseChange b).obj H).X) :
    descentBasePoint b a ha H' (y ≫ φ.hom.hom) =
      descentBasePoint b a ha H y ≫ ((descentBaseChangeIso b a ha H).inv ≫
        (GroupScheme.baseChange a).map φ ≫ (descentBaseChangeIso b a ha H').hom).hom.hom := by
  change baseChangeSectionHom a _ (y ≫ φ.hom.hom) ≫
      (descentBaseChangeIso b a ha H').hom.hom.hom =
    (baseChangeSectionHom a _ y ≫ (descentBaseChangeIso b a ha H).hom.hom.hom) ≫ _
  rw [baseChangeSectionHom_naturality]
  simp only [Grp.comp_hom_hom, Category.assoc]
  congr 1
  have hid : (descentBaseChangeIso b a ha H).hom.hom.hom ≫
      (descentBaseChangeIso b a ha H).inv.hom.hom = 𝟙 _ :=
    congrArg (fun f => f.hom.hom) (descentBaseChangeIso b a ha H).hom_inv_id
  rw [← Category.assoc ((descentBaseChangeIso b a ha H).hom.hom.hom), hid, Category.id_comp]

/-- Galois transport of points commutes with base changes of homomorphisms. -/
theorem descentBasePoint_map {S S' : Scheme} (b : S' ⟶ S) (a : S' ⟶ S') (ha : a ≫ b = b)
    {H' H : GroupScheme S} (j : H' ⟶ H)
    (y : Over.mk (𝟙 S') ⟶ ((GroupScheme.baseChange b).obj H').X) :
    descentBasePoint b a ha H (y ≫ ((GroupScheme.baseChange b).map j).hom.hom) =
      descentBasePoint b a ha H' y ≫ ((GroupScheme.baseChange b).map j).hom.hom := by
  have n1 : (descentBaseChangeIso b a ha H').inv ≫
      (GroupScheme.baseChange a).map ((GroupScheme.baseChange b).map j) ≫
        (descentBaseChangeIso b a ha H).hom = (GroupScheme.baseChange b).map j :=
    (Iso.inv_comp_eq _).mpr (descentBaseChangeIso_naturality b a ha j)
  rw [descentBasePoint_comp, n1]

/-- The conjugate of an isomorphism between base changes of commutative group schemes by a
morphism `a` over the base: pull back along `a` and identify both sides with the original
base changes by the canonical descent isomorphisms. -/
def descentConj {S S' : Scheme} (b : S' ⟶ S) (a : S' ⟶ S') (ha : a ≫ b = b)
    {T U : CommGroupScheme S}
    (f : (CommGroupScheme.baseChange b).obj T ≅ (CommGroupScheme.baseChange b).obj U) :
    (CommGroupScheme.baseChange b).obj T ≅ (CommGroupScheme.baseChange b).obj U :=
  (CommGroupScheme.descentBaseChangeIso b a ha T).symm ≪≫
    (CommGroupScheme.baseChange a).mapIso f ≪≫ CommGroupScheme.descentBaseChangeIso b a ha U

/-- The underlying group homomorphism of `descentConj`. -/
theorem groupHom_descentConj_hom {S S' : Scheme} (b : S' ⟶ S) (a : S' ⟶ S')
    (ha : a ≫ b = b) {T U : CommGroupScheme S}
    (f : (CommGroupScheme.baseChange b).obj T ≅ (CommGroupScheme.baseChange b).obj U) :
    CommGroupScheme.groupHom (descentConj b a ha f).hom =
      (descentBaseChangeIso b a ha T.toGrp).inv ≫
        (GroupScheme.baseChange a).map (CommGroupScheme.groupHom f.hom) ≫
        (descentBaseChangeIso b a ha U.toGrp).hom :=
  rfl

/-- Galois transport of the image `f(t)` of a rational point `t` is `σ(f)(t)`. -/
theorem descentBasePoint_descentConj {S S' : Scheme} (b : S' ⟶ S) (a : S' ⟶ S')
    (ha : a ≫ b = b) {T U : CommGroupScheme S}
    (f : (CommGroupScheme.baseChange b).obj T ≅ (CommGroupScheme.baseChange b).obj U)
    (t : Over.mk (𝟙 S) ⟶ T.toGrp.X) :
    descentBasePoint b a ha U.toGrp
        (baseChangeSectionHom b T.toGrp t ≫ (CommGroupScheme.groupHom f.hom).hom.hom) =
      baseChangeSectionHom b T.toGrp t ≫
        (CommGroupScheme.groupHom (descentConj b a ha f).hom).hom.hom := by
  have e2 := descentBasePoint_comp b a ha (CommGroupScheme.groupHom f.hom)
    (baseChangeSectionHom b T.toGrp t)
  rw [StrongDescent.descentBasePoint_baseChangeSectionHom] at e2
  rw [e2, groupHom_descentConj_hom]

/-- Galois transport of the image `j(f(t))` of a rational point `t` is `j(σ(f)(t))`. -/
theorem descentBasePoint_baseChangeImage {S S' : Scheme} (b : S' ⟶ S) (a : S' ⟶ S')
    (ha : a ≫ b = b) {T U : CommGroupScheme S} {H : GroupScheme S} (j : U.toGrp ⟶ H)
    (f : (CommGroupScheme.baseChange b).obj T ≅ (CommGroupScheme.baseChange b).obj U)
    (t : Over.mk (𝟙 S) ⟶ T.toGrp.X) :
    descentBasePoint b a ha H
        ((baseChangeSectionHom b T.toGrp t ≫ (CommGroupScheme.groupHom f.hom).hom.hom) ≫
          ((GroupScheme.baseChange b).map j).hom.hom) =
      (baseChangeSectionHom b T.toGrp t ≫
        (CommGroupScheme.groupHom (descentConj b a ha f).hom).hom.hom) ≫
          ((GroupScheme.baseChange b).map j).hom.hom := by
  rw [descentBasePoint_map, descentBasePoint_descentConj]

/-- If `g` conjugates `j` into `j ∘ f⁻¹ ∘ f'`, it conjugates `j(f(y))` to `j(f'(y))`. -/
theorem conj_image_of_comparison {S S' : Scheme} (b : S' ⟶ S) {T U : CommGroupScheme S}
    {H : GroupScheme S} (j : U.toGrp ⟶ H)
    (f f' : (CommGroupScheme.baseChange b).obj T ≅ (CommGroupScheme.baseChange b).obj U)
    (g : Over.mk (𝟙 S') ⟶ ((GroupScheme.baseChange b).obj H).X)
    (hg : (GroupScheme.baseChange b).map j ≫ (((GroupScheme.baseChange b).obj H).innerIso g).hom =
      CommGroupScheme.groupHom (f.symm ≪≫ f').hom ≫ (GroupScheme.baseChange b).map j)
    (y : Over.mk (𝟙 S') ⟶ ((GroupScheme.baseChange b).obj T.toGrp).X) :
    g * ((y ≫ (CommGroupScheme.groupHom f.hom).hom.hom) ≫
        ((GroupScheme.baseChange b).map j).hom.hom) * g⁻¹ =
      (y ≫ (CommGroupScheme.groupHom f'.hom).hom.hom) ≫
        ((GroupScheme.baseChange b).map j).hom.hom := by
  have hconj := comp_innerIso_hom ((GroupScheme.baseChange b).obj H) g (Over.mk (𝟙 S'))
    ((y ≫ (CommGroupScheme.groupHom f.hom).hom.hom) ≫ ((GroupScheme.baseChange b).map j).hom.hom)
  rw [constantPoint_self] at hconj
  have hpt := congrArg (fun φ => (y ≫ (CommGroupScheme.groupHom f.hom).hom.hom) ≫ φ.hom.hom) hg
  simp only [Grp.comp_hom_hom] at hpt
  have hf : (CommGroupScheme.groupHom f.hom).hom.hom ≫
      (CommGroupScheme.groupHom (f.symm ≪≫ f').hom).hom.hom =
      (CommGroupScheme.groupHom f'.hom).hom.hom :=
    congrArg (fun φ => (CommGroupScheme.groupHom φ).hom.hom)
      (show f.hom ≫ (f.symm ≪≫ f').hom = f'.hom by simp)
  have h4 : (y ≫ (CommGroupScheme.groupHom f.hom).hom.hom) ≫
      (CommGroupScheme.groupHom (f.symm ≪≫ f').hom).hom.hom ≫
        ((GroupScheme.baseChange b).map j).hom.hom =
      (y ≫ (CommGroupScheme.groupHom f'.hom).hom.hom) ≫
        ((GroupScheme.baseChange b).map j).hom.hom := by
    rw [Category.assoc, ← Category.assoc (CommGroupScheme.groupHom f.hom).hom.hom, hf,
      Category.assoc]
  exact hconj.symm.trans ((Category.assoc _ _ _).trans (hpt.trans h4))

/-- Galois transport of `j(f(t))` is its conjugate by any `g` that conjugates `j` into
`j ∘ f⁻¹ ∘ σ(f)`. -/
theorem descentBasePoint_eq_conj {S S' : Scheme} (b : S' ⟶ S) (a : S' ⟶ S')
    (ha : a ≫ b = b) {T U : CommGroupScheme S} {H : GroupScheme S} (j : U.toGrp ⟶ H)
    (f : (CommGroupScheme.baseChange b).obj T ≅ (CommGroupScheme.baseChange b).obj U)
    (g : Over.mk (𝟙 S') ⟶ ((GroupScheme.baseChange b).obj H).X)
    (hg : (GroupScheme.baseChange b).map j ≫ (((GroupScheme.baseChange b).obj H).innerIso g).hom =
      CommGroupScheme.groupHom (f.symm ≪≫ descentConj b a ha f).hom ≫
        (GroupScheme.baseChange b).map j)
    (t : Over.mk (𝟙 S) ⟶ T.toGrp.X) :
    descentBasePoint b a ha H
        ((baseChangeSectionHom b T.toGrp t ≫ (CommGroupScheme.groupHom f.hom).hom.hom) ≫
          ((GroupScheme.baseChange b).map j).hom.hom) =
      g * ((baseChangeSectionHom b T.toGrp t ≫ (CommGroupScheme.groupHom f.hom).hom.hom) ≫
          ((GroupScheme.baseChange b).map j).hom.hom) * g⁻¹ :=
  (descentBasePoint_baseChangeImage b a ha j f t).trans
    (conj_image_of_comparison b j f (descentConj b a ha f) g hg
      (baseChangeSectionHom b T.toGrp t)).symm

variable {F : Type} [Field F]
local notation "K" => AlgebraicClosure F

namespace GaloisConj

/-- The Galois conjugate `σ(f)` of an isomorphism between the base changes to the algebraic
closure of two commutative group schemes over `F`: pull `f` back along `Spec σ` and identify
both sides with the original base changes by the canonical descent isomorphisms. -/
def iso (σ : K ≃ₐ[F] K) {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U) :
    (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U :=
  descentConj (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) f

/-- The Galois action on cocharacters carries `ν ≫ f` to `σ(ν) ≫ σ(f)`. -/
theorem galoisRepresentation_comp (σ : K ≃ₐ[F] K)
    {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) :
    cocharacterLattice.galoisRepresentation F K U σ (ν ≫ f.hom) =
      cocharacterLattice.galoisRepresentation F K T σ ν ≫ (iso σ f).hom := by
  rw [cocharacterLattice.galoisRepresentation_apply,
    cocharacterLattice.galoisRepresentation_apply]
  change Additive.ofMul (transportCocharacter (algebraBaseMap F K) (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) U.toGrp
      (CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom f.hom)) =
    Additive.ofMul (transportCocharacter (algebraBaseMap F K) (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) T.toGrp (CommGroupScheme.groupHom ν) ≫
        ((descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) T.toGrp).inv ≫
          (GroupScheme.baseChange (galoisBaseMap F K σ)).map (CommGroupScheme.groupHom f.hom) ≫
          (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
            (galoisBaseMap_over F K σ) U.toGrp).hom))
  congr 1
  simp only [transportCocharacter, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

end GaloisConj

/-- The Galois action on the cocharacters of a torus is invertible. -/
theorem torusAction_apply_inv {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)
    (σ : K ≃ₐ[F] K) (ν : a.lattice K) :
    torusAction a σ (torusAction a σ⁻¹ ν) = ν := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-- Dual pullback along a Galois conjugate isomorphism. -/
theorem dualPullback_galoisConj {G H : GroupScheme (Spec (CommRingCat.of F))}
    (b : Choice F H) (a : Choice F G) (σ : K ≃ₐ[F] K)
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
    (z : TorusDualPoints a) :
    dualPullback b a (GaloisConj.iso σ f).hom z =
      (dualPullback b a f.hom (z.comp (torusAction a σ).toAddMonoidHom.toMultiplicative)).comp
        (torusAction b σ⁻¹).toAddMonoidHom.toMultiplicative := by
  refine MonoidHom.ext fun v => ?_
  change z (Multiplicative.ofAdd (Multiplicative.toAdd v ≫ (GaloisConj.iso σ f).hom)) =
    z (Multiplicative.ofAdd (torusAction a σ
      (torusAction b σ⁻¹ (Multiplicative.toAdd v) ≫ f.hom)))
  have h := GaloisConj.galoisRepresentation_comp σ f (torusAction b σ⁻¹ (Multiplicative.toAdd v))
  have h' : torusAction a σ (torusAction b σ⁻¹ (Multiplicative.toAdd v) ≫ f.hom) =
      Multiplicative.toAdd v ≫ (GaloisConj.iso σ f).hom := by
    refine h.trans ?_
    exact congrArg (· ≫ (GaloisConj.iso σ f).hom) (torusAction_apply_inv b σ _)
  rw [h']

variable [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

/-- A Galois conjugate of an admissible isomorphism is admissible. The conjugator is
`g_σ x h_σ⁻¹`, where `g_σ` and `h_σ` realize the Galois action of `σ` on the two dual tori
in the L-groups of `G` and of the endoscopic group. -/
theorem AdmissibleVia.galoisConj (M : DualModel F G L) (A : EllipticTriple F L)
    {b : Choice F A.H} {a : Choice F G}
    {f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus}
    {x : ComplexGL L.n} (h : AdmissibleVia M A b a f x) (σ : K ≃ₐ[F] K) :
    ∃ x', AdmissibleVia M A b a (GaloisConj.iso σ f) x' := by
  obtain ⟨ga, hga, hga'⟩ := (M.isDual a).2.2.2.2.2 σ
  obtain ⟨hb, hhb, hhb'⟩ := (A.model.isDual b).2.2.2.2.2 σ
  refine ⟨ga * x * hb⁻¹, ?_, fun z => ?_⟩
  · have h1 : ((ga, σ) : ComplexGL L.n × Gal(AlgebraicClosure F/F)) ∈ L.group := hga
    have h2 : ((hb, σ) : ComplexGL L.n × Gal(AlgebraicClosure F/F)) ∈ L.group := A.D.le hhb
    have h3 : ((x, 1) : ComplexGL L.n × Gal(AlgebraicClosure F/F)) ∈ L.group := h.1
    have h4 := L.group.mul_mem (L.group.mul_mem h1 h3) (L.group.inv_mem h2)
    change ((ga * x * hb⁻¹, 1) : ComplexGL L.n × Gal(AlgebraicClosure F/F)) ∈ L.group
    convert h4 using 1
    refine Prod.ext rfl ?_
    simp
  · show ga * x * hb⁻¹ * A.model.embed b (dualPullback b a (GaloisConj.iso σ f).hom z) *
        (ga * x * hb⁻¹)⁻¹ = M.embed a z
    rw [dualPullback_galoisConj, ← hhb']
    have e1 := h.2 (z.comp (torusAction a σ).toAddMonoidHom.toMultiplicative)
    have e2 := hga' (z.comp (torusAction a σ).toAddMonoidHom.toMultiplicative)
    have e3 : (z.comp (torusAction a σ).toAddMonoidHom.toMultiplicative).comp
        (torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative = z := by
      refine MonoidHom.ext fun v => ?_
      change z (Multiplicative.ofAdd (torusAction a σ (torusAction a σ⁻¹
        (Multiplicative.toAdd v)))) = z v
      rw [torusAction_apply_inv]
      rfl
    rw [e3] at e2
    have e1' : A.model.embed b (dualPullback b a f.hom
        (z.comp (torusAction a σ).toAddMonoidHom.toMultiplicative)) =
        x⁻¹ * M.embed a (z.comp (torusAction a σ).toAddMonoidHom.toMultiplicative) * x := by
      rw [← e1]
      group
    rw [e1', ← e2]
    group

omit [NumberField F] in
/-- Galois transport of a point over the algebraic closure is the action of `σ` on the
corresponding point of `G(K)`. -/
theorem baseChangeBasePointsEquiv_descentBasePoint (σ : K ≃ₐ[F] K)
    (y : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)) :
    baseChangeBasePointsEquiv (algebraBaseMap F K) G
        (descentBasePoint (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
          G y) =
      G.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K))
        (baseChangeBasePointsEquiv (algebraBaseMap F K) G y) := by
  apply Over.OverMorphism.ext
  rw [baseChangeBasePointsEquiv_left, descentBasePoint_fst, affinePointMap_apply]
  change _ = galoisBaseMap F K σ ≫ (baseChangeBasePointsEquiv (algebraBaseMap F K) G y).left
  rw [baseChangeBasePointsEquiv_left]

/-- Galois transport of the image point `i(f(t))` is its conjugate by the point `g` that
compares `f` with its Galois conjugate. -/
theorem AdmissibleVia.exists_descentBasePoint_eq_conj (M : DualModel F G L)
    (A : EllipticTriple F L) {b : Choice F A.H} (t : rationalPoints b.torus.toGrp) {a : Choice F G}
    {f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus}
    {x : ComplexGL L.n} (h : AdmissibleVia M A b a f x) (σ : K ≃ₐ[F] K) :
    ∃ g, descentBasePoint (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) G
        (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion)
          (rationalPoints.map (CommGroupScheme.groupHom f.hom)
            (baseChangeSectionHom (algebraBaseMap F K) b.torus.toGrp t))) =
      g * rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion)
          (rationalPoints.map (CommGroupScheme.groupHom f.hom)
            (baseChangeSectionHom (algebraBaseMap F K) b.torus.toGrp t)) * g⁻¹ := by
  obtain ⟨x', hx'⟩ := AdmissibleVia.galoisConj M A h σ
  obtain ⟨g, hg⟩ := exists_isConjugationComparison M A h hx'
  exact ⟨g, descentBasePoint_eq_conj (algebraBaseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) a.inclusion f g hg t⟩

/-- The image of a rational point of the endoscopic torus under an admissible isomorphism
has a Galois-stable geometric conjugacy class in `G`. -/
theorem AdmissibleVia.isGaloisStableClass (M : DualModel F G L) (A : EllipticTriple F L)
    {b : Choice F A.H} (t : rationalPoints b.torus.toGrp) {a : Choice F G}
    {f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus}
    {x : ComplexGL L.n} (h : AdmissibleVia M A b a f x) :
    IsGaloisStableClass (baseChangeBasePointsEquiv (algebraBaseMap F K) G
      (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion)
        (rationalPoints.map (CommGroupScheme.groupHom f.hom)
          (baseChangeSectionHom (algebraBaseMap F K) b.torus.toGrp t)))) := by
  intro σ
  obtain ⟨g, hg⟩ := AdmissibleVia.exists_descentBasePoint_eq_conj M A t h σ
  rw [← baseChangeBasePointsEquiv_descentBasePoint, hg, map_mul, map_mul, map_inv]
  exact (isConj_iff.mpr ⟨_, rfl⟩).symm

/-- The image in `G` of a rational point of an endoscopic torus under an admissible
isomorphism has a Galois-stable geometric class: the first of the steps stated in
`Langlands.Stabilization.Elliptic.RationalTransferSteps`. -/
theorem admissibleImageGaloisStable : AdmissibleImageGaloisStableStatement := by
  intro F _ _ G L M A b t a f x h
  exact AdmissibleVia.isGaloisStableClass M A t h

end Langlands.Stabilization.Elliptic
