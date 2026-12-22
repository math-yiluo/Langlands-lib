import Langlands.Stabilization.Elliptic.RationalTransfer
import Langlands.Stabilization.Elliptic.RegularTransferUnique
import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.Torus.FrobeniusConjugate
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.Torus.SplittingAssembly

/-! # Descent of strongly regular elliptic representatives with the same stable class -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits
open _root_.CategoryTheory.CartesianMonoidalCategory
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F]
local notation "K" => AlgebraicClosure F

namespace StrongDescent

variable {G : GroupScheme (Spec (CommRingCat.of F))}

theorem section_ext {S S' : Scheme} (b : S' ⟶ S) (H : GroupScheme S)
    {x y : Over.mk (𝟙 S') ⟶ ((GroupScheme.baseChange b).obj H).X}
    (h : x.left ≫ pullback.fst H.X.hom b = y.left ≫ pullback.fst H.X.hom b) :
    x = y := by
  apply (baseChangeBasePointsEquiv b H).injective
  apply Over.OverMorphism.ext
  rw [baseChangeBasePointsEquiv_left, baseChangeBasePointsEquiv_left]
  exact h

/-- Galois transport fixes the base change of a rational section. -/
theorem descentBasePoint_baseChangeSectionHom {S S' : Scheme} (b : S' ⟶ S) (a : S' ⟶ S')
    (ha : a ≫ b = b) (H : GroupScheme S) (x : Over.mk (𝟙 S) ⟶ H.X) :
    descentBasePoint b a ha H (baseChangeSectionHom b H x) = baseChangeSectionHom b H x := by
  apply section_ext b H
  rw [descentBasePoint_fst, baseChangeSectionHom_fst]
  exact Eq.trans (by rw [← Category.assoc, ha]) rfl

/-- Galois transport is compatible with inner automorphisms on points. -/
theorem descentBasePoint_comp_innerIso {S S' : Scheme} (b : S' ⟶ S) (a : S' ⟶ S')
    (ha : a ≫ b = b) (H : GroupScheme S)
    (x g : Over.mk (𝟙 S') ⟶ ((GroupScheme.baseChange b).obj H).X) :
    descentBasePoint b a ha H (x ≫ (((GroupScheme.baseChange b).obj H).innerIso g).hom.hom.hom) =
      descentBasePoint b a ha H x ≫
        (((GroupScheme.baseChange b).obj H).innerIso (descentBasePoint b a ha H g)).hom.hom.hom := by
  have h := congrArg (fun φ => baseChangeBasePoint a ((GroupScheme.baseChange b).obj H) x ≫
    φ.hom.hom) (descentBasePoint_innerIso b a ha H g)
  simp only [Grp.comp_hom_hom, ← Category.assoc] at h
  change baseChangeSectionHom a _ (x ≫ (((GroupScheme.baseChange b).obj H).innerIso g).hom.hom.hom) ≫
      (descentBaseChangeIso b a ha H).hom.hom.hom = _
  rw [baseChangeSectionHom_naturality]
  exact h

/-- Galois transport of a point conjugating one base-changed rational section to another
conjugates them as well. -/
theorem descentBasePoint_conj {S S' : Scheme} (b : S' ⟶ S) (a : S' ⟶ S')
    (ha : a ≫ b = b) (H : GroupScheme S) (x y : Over.mk (𝟙 S) ⟶ H.X)
    (g : Over.mk (𝟙 S') ⟶ ((GroupScheme.baseChange b).obj H).X)
    (hg : g * baseChangeSectionHom b H x * g⁻¹ = baseChangeSectionHom b H y) :
    descentBasePoint b a ha H g * baseChangeSectionHom b H x *
        (descentBasePoint b a ha H g)⁻¹ = baseChangeSectionHom b H y := by
  have hc : ∀ z, baseChangeSectionHom b H x ≫
      (((GroupScheme.baseChange b).obj H).innerIso z).hom.hom.hom =
        z * baseChangeSectionHom b H x * z⁻¹ := by
    intro z
    rw [comp_innerIso_hom, constantPoint_self]
  have h := descentBasePoint_comp_innerIso b a ha H (baseChangeSectionHom b H x) g
  rw [hc, hg, descentBasePoint_baseChangeSectionHom, descentBasePoint_baseChangeSectionHom,
    hc] at h
  exact h.symm

theorem conj_comm_aux {M : Type*} [Group M] (p u w : M) :
    p⁻¹ * w * p * u = u * (p⁻¹ * w * p) ↔ w * (p * u * p⁻¹) = (p * u * p⁻¹) * w := by
  constructor <;> intro h
  · calc w * (p * u * p⁻¹) = p * (p⁻¹ * w * p * u) * p⁻¹ := by group
      _ = p * (u * (p⁻¹ * w * p)) * p⁻¹ := by rw [h]
      _ = (p * u * p⁻¹) * w := by group
  · calc p⁻¹ * w * p * u = p⁻¹ * (w * (p * u * p⁻¹)) * p := by group
      _ = p⁻¹ * ((p * u * p⁻¹) * w) * p := by rw [h]
      _ = u * (p⁻¹ * w * p) := by group

/-- The base change of the centralizer torus represents the centralizer of the base-changed
section. -/
theorem isRepresentedBy_baseChange (r : StrongRepresentative F G) :
    (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).pointCentralizer
      (baseChangeSectionHom (algebraBaseMap F K) G r.element)).IsRepresentedBy
        ((GroupScheme.baseChange (algebraBaseMap F K)).map r.a.inclusion) := by
  have hrep := r.centralizer.baseChange (algebraBaseMap F K)
  rw [pointCentralizer_baseChange] at hrep
  change (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).pointCentralizer
    ((baseChangeBasePointsEquiv (algebraBaseMap F K) G).symm
      (toUnit (Over.mk (algebraBaseMap F K)) ≫ r.element))).IsRepresentedBy _ at hrep
  rw [baseChangeBasePointsEquiv_symm_toUnit] at hrep
  exact hrep

/-- Conjugating the base-changed centralizer torus of `r` by a point taking the section of `r`
to the section of `r'` represents the centralizer of the section of `r'`. -/
theorem isRepresentedBy_conj (r r' : StrongRepresentative F G)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hg : g * baseChangeSectionHom (algebraBaseMap F K) G r.element * g⁻¹ =
      baseChangeSectionHom (algebraBaseMap F K) G r'.element) :
    (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).pointCentralizer
      (baseChangeSectionHom (algebraBaseMap F K) G r'.element)).IsRepresentedBy
        ((GroupScheme.baseChange (algebraBaseMap F K)).map r.a.inclusion ≫
          (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso g).hom) := by
  have hrep := isRepresentedBy_baseChange r
  refine ⟨(hrep.comp_iso _).1, ?_⟩
  ext V w
  rw [MaximalTorusParameterExistence.mem_range_comp_innerIso_iff, hrep.2, mem_pointCentralizer,
    mem_pointCentralizer, ← hg, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]
  have hcp : ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).constantPoint g V =
      toUnit V ≫ g := by
    unfold constantPoint
    rw [toUnit_unique (Over.homMk (U := V) (V := Over.mk (𝟙 (Spec (CommRingCat.of K))))
      V.hom (by simp)) (toUnit V)]
  rw [hcp]
  exact conj_comm_aux _ _ _

/-- The isomorphism of the base-changed centralizer tori given by conjugation by `g`. -/
def conjIso (r r' : StrongRepresentative F G)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hg : g * baseChangeSectionHom (algebraBaseMap F K) G r.element * g⁻¹ =
      baseChangeSectionHom (algebraBaseMap F K) G r'.element) :
    (GroupScheme.baseChange (algebraBaseMap F K)).obj r.a.torus.toGrp ≅
      (GroupScheme.baseChange (algebraBaseMap F K)).obj r'.a.torus.toGrp :=
  SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy (isRepresentedBy_conj r r' g hg)
    (isRepresentedBy_baseChange r')

theorem conjIso_hom_comp (r r' : StrongRepresentative F G)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hg : g * baseChangeSectionHom (algebraBaseMap F K) G r.element * g⁻¹ =
      baseChangeSectionHom (algebraBaseMap F K) G r'.element) :
    (conjIso r r' g hg).hom ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map r'.a.inclusion =
      (GroupScheme.baseChange (algebraBaseMap F K)).map r.a.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso g).hom :=
  SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp _ _

/-- Two points conjugating the base-changed section of `r` to that of `r'` differ by a point of
the base-changed centralizer torus of `r`, so they restrict to the same conjugation on it. -/
theorem inclusion_innerIso_eq (r r' : StrongRepresentative F G)
    (g g' : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hg : g * baseChangeSectionHom (algebraBaseMap F K) G r.element * g⁻¹ =
      baseChangeSectionHom (algebraBaseMap F K) G r'.element)
    (hg' : g' * baseChangeSectionHom (algebraBaseMap F K) G r.element * g'⁻¹ =
      baseChangeSectionHom (algebraBaseMap F K) G r'.element) :
    (GroupScheme.baseChange (algebraBaseMap F K)).map r.a.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso g').hom =
      (GroupScheme.baseChange (algebraBaseMap F K)).map r.a.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso g).hom := by
  set x := baseChangeSectionHom (algebraBaseMap F K) G r.element
  have h := hg.trans hg'.symm
  have hcomm : (g⁻¹ * g') * x = x * (g⁻¹ * g') := by
    calc (g⁻¹ * g') * x = g⁻¹ * (g' * x * g'⁻¹) * g' := by group
      _ = g⁻¹ * (g * x * g⁻¹) * g' := by rw [← h]
      _ = x * (g⁻¹ * g') := by group
  obtain ⟨τ, hτ⟩ := exists_torus_point_of_commute r (g⁻¹ * g') hcomm
  have hg'eq : g' = g * (τ ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map
      r.a.inclusion).hom.hom) := by
    rw [hτ]; group
  rw [hg'eq, innerIso_mul_hom, ← Category.assoc, ← innerIso_hom_comp]
  erw [FiniteOrderStableTorusReduction.innerIso_hom_eq_id_of_comm
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj r.a.torus) τ]
  erw [Category.id_comp]

/-- Cancellation of a homomorphism whose underlying morphism is a monomorphism. -/
theorem cancel_mono_hom {S : Scheme} {A B C : GroupScheme S} {f f' : A ⟶ B} (i : B ⟶ C)
    [Mono i.hom.hom] (h : f ≫ i = f' ≫ i) : f = f' := by
  refine hom_ext_points fun V y => ?_
  have h' := congrArg (fun φ => y ≫ φ.hom.hom) h
  simp only [Grp.comp_hom_hom, ← Category.assoc] at h'
  exact (cancel_mono i.hom.hom).mp h'

/-- Conjugation by `g`, followed by the inclusion of the second torus, is compatible with the
canonical Galois descent data. -/
theorem conjIso_galois_comp (r r' : StrongRepresentative F G)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hg : g * baseChangeSectionHom (algebraBaseMap F K) G r.element * g⁻¹ =
      baseChangeSectionHom (algebraBaseMap F K) G r'.element) (σ : K ≃ₐ[F] K) :
    ((GroupScheme.baseChange (galoisBaseMap F K σ)).map (conjIso r r' g hg).hom ≫
        (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) r'.a.torus.toGrp).hom) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map r'.a.inclusion =
      ((descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) r.a.torus.toGrp).hom ≫ (conjIso r r' g hg).hom) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map r'.a.inclusion := by
  have hσ := descentBasePoint_conj (algebraBaseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) G r.element r'.element g hg
  rw [Category.assoc, ← descentBaseChangeIso_naturality, ← Category.assoc,
    ← Functor.map_comp, conjIso_hom_comp, descent_conjugate_inclusion,
    descentBaseChangeIso_naturality, Category.assoc, Category.assoc,
    conjIso_hom_comp, inclusion_innerIso_eq r r' g _ hg hσ]

/-- Conjugation by `g` is compatible with the canonical Galois descent data of the two tori. -/
theorem conjIso_galois (r r' : StrongRepresentative F G)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hg : g * baseChangeSectionHom (algebraBaseMap F K) G r.element * g⁻¹ =
      baseChangeSectionHom (algebraBaseMap F K) G r'.element) (σ : K ≃ₐ[F] K) :
    (GroupScheme.baseChange (galoisBaseMap F K σ)).map (conjIso r r' g hg).hom ≫
        (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) r'.a.torus.toGrp).hom =
      (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) r.a.torus.toGrp).hom ≫ (conjIso r r' g hg).hom := by
  have : Mono ((GroupScheme.baseChange (algebraBaseMap F K)).map
      r'.a.inclusion).hom.hom := (isRepresentedBy_baseChange r').1
  exact cancel_mono_hom _ (conjIso_galois_comp r r' g hg σ)

/-- Base change of rational points to the algebraic closure is injective. -/
theorem baseChangeSectionHom_injective (H : GroupScheme (Spec (CommRingCat.of F)))
    {x y : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ H.X}
    (h : baseChangeSectionHom (algebraBaseMap F K) H x =
      baseChangeSectionHom (algebraBaseMap F K) H y) : x = y := by
  have : Epi (algebraBaseMap F K) :=
    inferInstanceAs (Epi (Spec.map (CommRingCat.ofHom (algebraMap F K))))
  apply Over.OverMorphism.ext
  have h1 := congrArg (fun z => z.left ≫ pullback.fst H.X.hom (algebraBaseMap F K)) h
  simp only [baseChangeSectionHom_fst] at h1
  exact (cancel_epi _).mp h1

theorem isAffineHom_torus (r : StrongRepresentative F G) :
    IsAffineHom r.a.torus.toGrp.X.hom := by
  have : IsAffine r.a.torus.toGrp.X.left :=
    SplittingAssembly.isAffine_of_isTorus _ r.a.isMaximal.1
  infer_instance

section Main

variable [NumberField F]

/-- The isomorphism of centralizer tori over `F` obtained by Galois descent of conjugation
by `g`. -/
def descendedIso (r r' : StrongRepresentative F G)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hg : g * baseChangeSectionHom (algebraBaseMap F K) G r.element * g⁻¹ =
      baseChangeSectionHom (algebraBaseMap F K) G r'.element) :
    r.a.torus.toGrp ≅ r'.a.torus.toGrp :=
  haveI := isAffineHom_torus r
  haveI := isAffineHom_torus r'
  Descent.GaloisHom.iso (conjIso r r' g hg).hom (conjIso_galois r r' g hg)

theorem baseChange_descendedIso_hom (r r' : StrongRepresentative F G)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hg : g * baseChangeSectionHom (algebraBaseMap F K) G r.element * g⁻¹ =
      baseChangeSectionHom (algebraBaseMap F K) G r'.element) :
    (GroupScheme.baseChange (algebraBaseMap F K)).map (descendedIso r r' g hg).hom =
      (conjIso r r' g hg).hom :=
  haveI := isAffineHom_torus r
  haveI := isAffineHom_torus r'
  Descent.GaloisHom.baseChange_iso_hom (conjIso r r' g hg).hom (conjIso_galois r r' g hg)

/-- The descended isomorphism as an isomorphism of commutative group schemes. -/
def torusIso (r r' : StrongRepresentative F G)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hg : g * baseChangeSectionHom (algebraBaseMap F K) G r.element * g⁻¹ =
      baseChangeSectionHom (algebraBaseMap F K) G r'.element) :
    r.a.torus ≅ r'.a.torus where
  hom := Additive.ofMul (descendedIso r r' g hg).hom
  inv := Additive.ofMul (descendedIso r r' g hg).inv
  hom_inv_id := congrArg Additive.ofMul (descendedIso r r' g hg).hom_inv_id
  inv_hom_id := congrArg Additive.ofMul (descendedIso r r' g hg).inv_hom_id

theorem torusIso_isConjugationComparison (r r' : StrongRepresentative F G)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hg : g * baseChangeSectionHom (algebraBaseMap F K) G r.element * g⁻¹ =
      baseChangeSectionHom (algebraBaseMap F K) G r'.element) :
    r.a.IsConjugationComparison K r'.a g
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso (torusIso r r' g hg)) := by
  unfold Choice.IsConjugationComparison
  change _ = (GroupScheme.baseChange (algebraBaseMap F K)).map (descendedIso r r' g hg).hom ≫ _
  rw [baseChange_descendedIso_hom, conjIso_hom_comp]

theorem torusIso_point (r r' : StrongRepresentative F G)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hg : g * baseChangeSectionHom (algebraBaseMap F K) G r.element * g⁻¹ =
      baseChangeSectionHom (algebraBaseMap F K) G r'.element) :
    rationalPoints.map (CommGroupScheme.groupHom (torusIso r r' g hg).hom) r.t = r'.t := by
  have : Mono r'.a.inclusion.hom.hom := r'.centralizer.1
  apply (cancel_mono r'.a.inclusion.hom.hom).mp
  apply baseChangeSectionHom_injective G
  change baseChangeSectionHom (algebraBaseMap F K) G
      ((r.t ≫ (descendedIso r r' g hg).hom.hom.hom) ≫ r'.a.inclusion.hom.hom) =
    baseChangeSectionHom (algebraBaseMap F K) G r'.element
  rw [Category.assoc, ← Grp.comp_hom_hom, baseChangeSectionHom_naturality, Functor.map_comp,
    baseChange_descendedIso_hom, conjIso_hom_comp, Grp.comp_hom_hom, ← Category.assoc,
    ← baseChangeSectionHom_naturality]
  change baseChangeSectionHom (algebraBaseMap F K) G r.element ≫ _ = _
  rw [comp_innerIso_hom, constantPoint_self, hg]

/-- Two strong representatives with the same geometric class have centralizer tori identified
over `F` compatibly with their sections and with conjugation over the algebraic closure. -/
theorem exists_descent (r r' : StrongRepresentative F G) (h : r.stable = r'.stable) :
    ∃ (f : r.a.torus ≅ r'.a.torus)
      (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)),
      rationalPoints.map (CommGroupScheme.groupHom f.hom) r.t = r'.t ∧
      r.a.IsConjugationComparison K r'.a g
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f) := by
  have h' : ConjClasses.mk (extendSection F G K r.element) =
      ConjClasses.mk (extendSection F G K r'.element) := h
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h')
  have hg : (baseChangeBasePointsEquiv (algebraBaseMap F K) G).symm c *
      baseChangeSectionHom (algebraBaseMap F K) G r.element *
      ((baseChangeBasePointsEquiv (algebraBaseMap F K) G).symm c)⁻¹ =
      baseChangeSectionHom (algebraBaseMap F K) G r'.element := by
    apply (baseChangeBasePointsEquiv (algebraBaseMap F K) G).injective
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply,
      baseChangeBasePointsEquiv_baseChangeSectionHom,
      baseChangeBasePointsEquiv_baseChangeSectionHom]
    exact hc
  generalize (baseChangeBasePointsEquiv (algebraBaseMap F K) G).symm c = g at hg
  exact ⟨torusIso r r' g hg, g, torusIso_point r r' g hg,
    torusIso_isConjugationComparison r r' g hg⟩

end Main

end StrongDescent

/-- Kottwitz 1982, §3: two rational strongly regular elliptic representatives with the same
stable class have centralizer tori identified over `F`. -/
theorem strongRepresentativeDescent : StrongRepresentativeDescentStatement :=
  fun r r' h => StrongDescent.exists_descent r r' h

end Langlands.Stabilization.Elliptic
