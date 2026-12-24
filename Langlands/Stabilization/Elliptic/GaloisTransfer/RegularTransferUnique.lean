import Langlands.Stabilization.Elliptic.RegularTransferUnique
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransfer
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularPairUniqueness
import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.FiniteOrderStableTorusReduction

/-! # Uniqueness of the regular pair attached to an endoscopic class -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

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

section Unique

variable [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
variable (M : DualModel F G L) (A : GaloisEllipticTriple F L)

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

end Unique

section Main

variable [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

/-- **Uniqueness in Kottwitz §6.10(b).** Two regular pairs attached to the same endoscopic
class coincide. -/
theorem comesFrom_unique (M : DualModel F G L) (A : GaloisEllipticTriple F L)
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

end Langlands.Stabilization.Elliptic.GaloisTransfer
