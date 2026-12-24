import Langlands.Endoscopy.SimultaneousTransfer.RowKernel
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.Endoscopy.SimultaneousTransfer.StableCentralizer
import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.Rational.NormalizerGaloisAction
import Langlands.GroupScheme.Torus.FrobeniusConjugate
import Langlands.GroupScheme.FiniteOrderStableTorusReduction
import Langlands.GroupScheme.IdentityComponent.Transport

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.RegularModel
open Langlands.GroupScheme GaloisPointComparison StableRepresentatives
open private StableRepresentatives.fixed_baseChange StableRepresentatives.fixed_comap
  StableRepresentatives.adjoint_baseChange from
  Langlands.Endoscopy.SimultaneousTransfer.StableCentralizer

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {p q : rationalPoints G} (m : RegularModel α p) (n : RegularModel α q)
local notation "K" => AlgebraicClosure F
local notation "B" => algebraBaseMap F (AlgebraicClosure F)
local notation "bc" => GroupScheme.baseChange B
local notation "Gbar" => CategoryTheory.Functor.obj (bc) G
local notation "up" => rationalExtend F K G

/-- The canonical identification over the base field restricts every geometric conjugator. -/
def Transports (e : m.Z ≅ n.Z) : Prop :=
  ∀ x : rationalPoints Gbar, (twistK α).conj x (up p) = up q →
    (bc).map e.hom ≫ (bc).map n.i = (bc).map m.i ≫ ((Gbar).innerIso x).inv

private theorem same_restriction {x y : rationalPoints Gbar}
    (hx : (twistK α).conj x (up p) = up q) (hy : (twistK α).conj y (up p) = up q) :
    (bc).map m.i ≫ ((Gbar).innerIso x).inv = (bc).map m.i ≫ ((Gbar).innerIso y).inv := by
  have hc : (twistK α).conj (x * y⁻¹) (up p) = up p := by
    rw [TwistedSpace.conj_mul, hx, ← hy, ← TwistedSpace.conj_mul, mul_inv_cancel,
      twistedSpace_conj_one]
  obtain ⟨z, hz⟩ := mem_range_of_fixed m.represents _ ((conj_eq_self_iff α p _).mp hc)
  have hfix : (bc).map m.i ≫ ((Gbar).innerIso (x * y⁻¹)).hom = (bc).map m.i := by
    rw [← hz]
    have hzi : (((bc).obj m.Z).innerIso z).hom = 𝟙 _ :=
      FiniteOrderStableTorusReduction.innerIso_hom_eq_id_of_comm
        ((CommGroupScheme.baseChange B).obj m.full) z
    exact (innerIso_hom_comp ((bc).map m.i) z).symm.trans (by rw [hzi, Category.id_comp])
  rw [innerIso_mul_hom, innerIso_inv_hom, ← Category.assoc] at hfix
  rw [← cancel_mono ((Gbar).innerIso x).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    hfix]

private theorem geometric_iso {x : rationalPoints Gbar}
    (hx : (twistK α).conj x (up p) = up q) :
    ∃ e : (bc).obj m.Z ≅ (bc).obj n.Z,
      e.hom ≫ (bc).map n.i = (bc).map m.i ≫ ((Gbar).innerIso x).inv := by
  let a := (Gbar).innerIso x
  have hs : a.hom ≫ ((bc).mapIso (adjointAt α p)).hom =
      ((bc).mapIso (adjointAt α q)).hom ≫ a.hom := by
    simp only [rationalExtend_eq_baseChangeBasePoint] at hx
    rw [StableRepresentatives.adjoint_baseChange, StableRepresentatives.adjoint_baseChange, ← hx]
    exact (adjointAt_conj _ _ _).symm
  have hr := (StableRepresentatives.fixed_baseChange m.represents).comp_iso a.symm
  rw [Iso.symm_inv, StableRepresentatives.fixed_comap _ _ _ hs] at hr
  exact ⟨hr.isoOfIsRepresentedBy (StableRepresentatives.fixed_baseChange n.represents),
    hr.isoOfIsRepresentedBy_hom_comp (StableRepresentatives.fixed_baseChange n.represents)⟩

private theorem square {C : Type*} [Category C] (D : C ⥤ C) {X Y Z : C}
    (i : X ⟶ Z) (j : Y ⟶ Z) (dx : D.obj X ⟶ X) (dy : D.obj Y ⟶ Y)
    (dz : D.obj Z ⟶ Z) (r s : Z ⟶ Z) (f : X ⟶ Y)
    (hi : D.map i ≫ dz = dx ≫ i) (hj : D.map j ≫ dz = dy ≫ j)
    (hr : D.map r ≫ dz = dz ≫ s) (hf : f ≫ j = i ≫ r) (hs : i ≫ s = i ≫ r) :
    (D.map f ≫ dy) ≫ j = (dx ≫ f) ≫ j := by
  rw [Category.assoc, ← hj, ← Category.assoc, ← Functor.map_comp, hf, Functor.map_comp,
    Category.assoc, hr, ← Category.assoc, hi, Category.assoc, hs, Category.assoc dx f, hf]

private theorem inv_square {C : Type*} [Category C] (D : C ⥤ C) {X : C}
    (d : D.obj X ⟶ X) (r s : X ≅ X) (h : D.map r.hom ≫ d = d ≫ s.hom) :
    D.map r.inv ≫ d = d ≫ s.inv := by
  rw [← cancel_mono s.hom, Category.assoc, ← h, ← Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id, D.map_id, Category.id_comp, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

private theorem inner_square {S T : Scheme.{u}} (b : T ⟶ S) (a : T ⟶ T) (ha : a ≫ b = b)
    (A : GroupScheme S) (x y : Over.mk (𝟙 T) ⟶ ((GroupScheme.baseChange b).obj A).X)
    (hy : y = baseChangeBasePoint a ((GroupScheme.baseChange b).obj A) x ≫
      (descentBaseChangeIso b a ha A).hom.hom.hom) :
    (GroupScheme.baseChange a).map (((GroupScheme.baseChange b).obj A).innerIso x).inv ≫
      (descentBaseChangeIso b a ha A).hom = (descentBaseChangeIso b a ha A).hom ≫
        (((GroupScheme.baseChange b).obj A).innerIso y).inv := by
  subst y
  exact inv_square (GroupScheme.baseChange a) (descentBaseChangeIso b a ha A).hom
    (((GroupScheme.baseChange b).obj A).innerIso x)
    (((GroupScheme.baseChange b).obj A).innerIso (descentBasePoint b a ha A x))
    (descentBasePoint_innerIso b a ha A x)

private theorem galois_inner {L : Type u} [Field L] [Algebra F L]
    (x : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F L)).obj G))
    (σ : L ≃ₐ[F] L) :
    let b := algebraBaseMap F L
    let a := galoisBaseMap F L σ
    let ha := galoisBaseMap_over F L σ
    let X := (GroupScheme.baseChange b).obj G
    (GroupScheme.baseChange a).map (X.innerIso x).inv ≫ (descentBaseChangeIso b a ha G).hom =
      (descentBaseChangeIso b a ha G).hom ≫ (X.innerIso (rationalConjugate F L G σ x)).inv :=
  inner_square (algebraBaseMap F L) (galoisBaseMap F L σ) (galoisBaseMap_over F L σ) G x
    (rationalConjugate F L G σ x) (rationalConjugate_eq_baseChange_descent (G := G) F L σ x)

private theorem compatible {x : rationalPoints Gbar} (hx : (twistK α).conj x (up p) = up q)
    (e : (bc).obj m.Z ≅ (bc).obj n.Z)
    (he : e.hom ≫ (bc).map n.i = (bc).map m.i ≫ ((Gbar).innerIso x).inv) (σ : K ≃ₐ[F] K) :
    (GroupScheme.baseChange (galoisBaseMap F K σ)).map e.hom ≫
      (descentBaseChangeIso B (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) n.Z).hom =
    (descentBaseChangeIso B (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) m.Z).hom ≫ e.hom := by
  let a := galoisBaseMap F K σ
  let ha := galoisBaseMap_over F K σ
  apply (StableRepresentatives.fixed_baseChange n.represents).hom_ext
  exact square (GroupScheme.baseChange a) ((bc).map m.i) ((bc).map n.i)
    (descentBaseChangeIso B a ha m.Z).hom (descentBaseChangeIso B a ha n.Z).hom
    (descentBaseChangeIso B a ha G).hom ((Gbar).innerIso x).inv
    ((Gbar).innerIso (rationalConjugate F K G σ x)).inv e.hom
    (descentBaseChangeIso_naturality B a ha m.i) (descentBaseChangeIso_naturality B a ha n.i)
    (galois_inner (G := G) x σ)
    he (m.same_restriction (conj_gal_eq α hx σ) hx)

private theorem unique_iso {X Y : GroupScheme (Spec (CommRingCat.of F))}
    {a b : X ≅ Y} (h : (bc).map a.hom = (bc).map b.hom) : a = b := by
  obtain ⟨h₁, h₂, h₃⟩ := fieldExtension_fpqc F K
  apply Iso.ext
  apply Grp.hom_ext
  apply (Over.pullback B).map_injective
  exact congrArg (fun f => f.hom.hom) h

private theorem descends {L : Type u} [Field L] [Algebra F L] [IsGalois F L]
    {X Y : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom X.X.hom] [IsAffineHom Y.X.hom]
    (e : (GroupScheme.baseChange (algebraBaseMap F L)).obj X ≅
      (GroupScheme.baseChange (algebraBaseMap F L)).obj Y)
    (h : ∀ σ : L ≃ₐ[F] L,
      (GroupScheme.baseChange (galoisBaseMap F L σ)).map e.hom ≫
        (descentBaseChangeIso (algebraBaseMap F L) (galoisBaseMap F L σ)
          (galoisBaseMap_over F L σ) Y).hom =
      (descentBaseChangeIso (algebraBaseMap F L) (galoisBaseMap F L σ)
        (galoisBaseMap_over F L σ) X).hom ≫ e.hom) :
    ∃ d : X ≅ Y, (GroupScheme.baseChange (algebraBaseMap F L)).map d.hom = e.hom :=
  ⟨Descent.GaloisHom.iso e.hom h, Descent.GaloisHom.baseChange_iso_hom e.hom h⟩

/-- Geometrically conjugate regular points have canonically isomorphic full centralizers. -/
theorem existsUnique_transport [CharZero F] (h : geometricConjugate α p q) :
    ∃! e, m.Transports n e := by
  obtain ⟨x, hx⟩ := (geometricConjugate_iff α p q).mp h
  obtain ⟨e, he⟩ := m.geometric_iso n hx
  have hc := m.compatible n hx e he
  obtain ⟨d, hd⟩ := descends (X := m.Z) (Y := n.Z) (L := K) e hc
  refine ⟨d, ?_, ?_⟩
  · intro y hy
    rw [hd, he, m.same_restriction hx hy]
  · intro d' hd'
    apply unique_iso
    rw [hd]
    exact (StableRepresentatives.fixed_baseChange n.represents).hom_ext ((hd' x hx).trans he.symm)

variable {m n}

theorem Transports.neutral {e : m.Z ≅ n.Z} (he : m.Transports n e) {x : rationalPoints Gbar}
    (hx : (twistK α).conj x (up p) = up q) :
    (bc).map ((IdentityComponent.mapIso e).hom ≫ identityComponentι n.Z ≫ n.i) =
      (bc).map (identityComponentι m.Z ≫ m.i) ≫ ((Gbar).innerIso x).inv := by
  rw [IdentityComponent.mapIso_hom_identityComponentι_assoc, Functor.map_comp,
    Functor.map_comp, he x hx, Functor.map_comp, Category.assoc]

end Langlands.Endoscopy.SimultaneousTransfer.RegularModel
