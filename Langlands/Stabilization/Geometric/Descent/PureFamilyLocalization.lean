import Langlands.Stabilization.Geometric.Descent.PureFamilyChange
import Langlands.GroupScheme.Descent.LocalGaloisInvariant
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.GroupScheme.SimplyConnected.FieldExtensionProof

/-! # Localization of a pure family from matching representatives -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.MW

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.PureFamily

universe u

variable {F : Type u} [Field F] [CharZero F]

/-- Change the base of all three groups of a component. -/
def baseComponent (A : Component F) (K : Type u) [Field K] [CharZero K] [Algebra F K] :
    Component K where
  G := (GroupScheme.baseChange (algebraBaseMap F K)).obj A.G
  reductive := connectedReductiveFieldExtensionStatement F K A.G A.reductive
  der := (GroupScheme.baseChange (algebraBaseMap F K)).obj A.der
  d := (GroupScheme.baseChange (algebraBaseMap F K)).map A.d
  derived := by
    let : IsAffineHom A.G.X.hom := A.reductive.isAffineHom
    exact A.derived.baseChange_of_eq _ (derivedSubgroup_baseChange_eq_of_field _ _)
  sc := (GroupScheme.baseChange (algebraBaseMap F K)).obj A.sc
  π := (GroupScheme.baseChange (algebraBaseMap F K)).map A.π
  cover := isSimplyConnectedCover_fieldExtension F K A.sc A.der A.π A.cover

variable {K : Type u} [Field K] [CharZero K] [Algebra F K] {A : Component F}

local notation "bFK" => algebraBaseMap F K
local notation "ptsFK" => baseChangePointsEquiv bFK

theorem change_derived (hA : IsDerivedSubgroup (A.π ≫ A.d)) :
    IsDerivedSubgroup ((baseComponent A K).π ≫ (baseComponent A K).d) := by
  let : IsAffineHom A.G.X.hom := A.reductive.isAffineHom
  change IsDerivedSubgroup ((GroupScheme.baseChange bFK).map A.π ≫ (GroupScheme.baseChange bFK).map A.d)
  rw [← Functor.map_comp]
  exact hA.baseChange_of_eq _ (derivedSubgroup_baseChange_eq_of_field _ _)

theorem change_project {T : Over (Spec (CommRingCat.of K))} (x : T ⟶ (baseComponent A K).sc.X) :
    ptsFK A.G T ((baseComponent A K).project x) = A.project (ptsFK A.sc T x) := by
  change ptsFK A.G T (x ≫ ((GroupScheme.baseChange bFK).map A.π ≫ (GroupScheme.baseChange bFK).map A.d).hom.hom) = _
  rw [← Functor.map_comp]
  exact baseChangePointsEquiv_comp bFK (A.π ≫ A.d) T x

/-- The isomorphism on derived groups determines the cover comparison when both
covering maps are invertible. -/
def liftIso {B : Component K} (hA : IsIso A.π) (hB : IsIso B.π)
    (e : (GroupScheme.baseChange bFK).obj A.G ≅ B.G) : ComponentLocalization A B where
  iso := e
  isoSC := (GroupScheme.baseChange bFK).mapIso (asIso A.π) ≪≫
    (baseComponent A K).derived.mapIso B.derived e ≪≫ (asIso B.π).symm
  lift := by
    have h : ((baseComponent A K).derived.mapIso B.derived e).hom ≫ B.d =
        (GroupScheme.baseChange bFK).map A.d ≫ e.hom := (baseComponent A K).derived.mapIso_hom_comp B.derived e
    simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom, asIso_inv,
      Category.assoc, IsIso.inv_hom_id_assoc, h, Functor.map_comp]

theorem forget_project {B : Component K} (l : ComponentLocalization A B)
    {T : Over (Spec (CommRingCat.of K))} (x : T ⟶ B.sc.X) :
    l.forget (B.project x) = A.project (l.forgetSC x) := by
  have hi : (B.π ≫ B.d) ≫ l.iso.inv = l.isoSC.inv ≫ (GroupScheme.baseChange bFK).map (A.π ≫ A.d) := by
    apply (cancel_mono l.iso.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, ← l.lift,
      Iso.inv_hom_id_assoc]
  unfold ComponentLocalization.forget ComponentLocalization.forgetSC Component.project
  rw [Category.assoc, ← Grp.comp_hom_hom, hi, Grp.comp_hom_hom, ← Category.assoc]
  exact baseChangePointsEquiv_comp bFK (A.π ≫ A.d) T _

variable (c : ClosureMap F K) {p : Cochain A} {q : Cochain (baseComponent A K)}
  (C : PureChart A p) (D : PureChart (baseComponent A K) q)

/-- Equality of the chosen cocycle values after extension to the local closure. -/
def Matches (c : ClosureMap F K) (p : Cochain A) (q : Cochain (baseComponent A K)) : Prop :=
  ∀ σ, ptsFK A.sc (barSpec K) (q σ) = c.embed ≫ p (c.res σ)

/-- Compatibility of the ambient charts with a given comparison isomorphism. -/
def Compares (l : ComponentLocalization C.B D.B) : Prop :=
  ∀ {T : Over (Spec (CommRingCat.of K))} (a : T ⟶ barSpec K) (x : T ⟶ D.B.G.X),
    ptsFK A.G T (D.e.toFun a x) = C.e.toFun (c.test a) (l.forget x)

private def comparison : LocalGroupIso D.B.G ((GroupScheme.baseChange bFK).obj C.B.G) (barSpec K) where
  toFun {T} a :=
    ((D.e.toFun a).trans (ptsFK A.G T)).trans
      ((C.e.symm.toFun (c.test a)).trans (ptsFK C.B.G T).symm)
  naturality {T T'} u a x := by
    apply (ptsFK C.B.G T').injective
    change ptsFK C.B.G T' ((ptsFK C.B.G T').symm
        (C.e.symm.toFun (c.test (u ≫ a)) (ptsFK A.G T' (D.e.toFun (u ≫ a) (u ≫ x))))) =
      ptsFK C.B.G T' (u ≫ (ptsFK C.B.G T).symm
        (C.e.symm.toFun (c.test a) (ptsFK A.G T (D.e.toFun a x))))
    have htest : c.test (u ≫ a) = (Over.map bFK).map u ≫ c.test a := by
      rw [ClosureMap.test, ClosureMap.test, Functor.map_comp, Category.assoc]
    rw [MulEquiv.apply_symm_apply, baseChangePointsEquiv_naturality, MulEquiv.apply_symm_apply,
      D.e.naturality, baseChangePointsEquiv_naturality, htest, C.e.symm.naturality]

private theorem comparison_apply {T : Over (Spec (CommRingCat.of K))}
    (a : T ⟶ barSpec K) (x : T ⟶ D.B.G.X) :
    C.e.toFun (c.test a) (ptsFK C.B.G T ((comparison c C D).toFun a x)) =
      ptsFK A.G T (D.e.toFun a x) := by
  change C.e.toFun (c.test a) (ptsFK C.B.G T ((ptsFK C.B.G T).symm
    ((C.e.toFun (c.test a)).symm (ptsFK A.G T (D.e.toFun a x))))) = _
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

private theorem comparison_invariant (h : Matches c p q) (σ : Field.absoluteGaloisGroup K)
    {T : Over (Spec (CommRingCat.of K))} (a : T ⟶ barSpec K) (x : T ⟶ D.B.G.X) :
    (comparison c C D).toFun (a ≫ galArrow σ) x = (comparison c C D).toFun a x := by
  have ht : c.test a ≫ galArrow (c.res σ) = c.test (a ≫ galArrow σ) := by
    rw [ClosureMap.test, ClosureMap.test, Category.assoc, ← c.commutes,
      Functor.map_comp, Category.assoc]
  have hv : ptsFK A.G T ((baseComponent A K).project (a ≫ q σ)) =
      A.project (c.test a ≫ p (c.res σ)) := by
    rw [change_project, baseChangePointsEquiv_naturality, h σ, ClosureMap.test, Category.assoc]
  apply (ptsFK C.B.G T).injective
  apply (C.e.toFun (c.test a)).injective
  rw [comparison_apply c C D a, D.inner σ a, C.inner (c.res σ) (c.test a), ht,
    comparison_apply, MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv, hv]

/-- For matching cocycles the comparison of the charts descends to the local field. -/
theorem exists_comparison (h : Matches c p q) (hC : IsIso C.B.π) (hD : IsIso D.B.π) :
    ∃ l : ComponentLocalization C.B D.B, Compares c C D l := by
  let : IsAffineHom D.B.G.X.hom := D.B.reductive.isAffineHom
  let : IsAffineHom ((GroupScheme.baseChange bFK).obj C.B.G).X.hom := (baseComponent C.B K).reductive.isAffineHom
  let e := comparison c C D
  have he : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      e.IsInvariant (algebraBaseMap K (AlgebraicClosure K))
        (galoisBaseMap K (AlgebraicClosure K) σ)
        (galoisBaseMap_over K (AlgebraicClosure K) σ) := by
    intro σ T a x
    exact comparison_invariant c C D h σ a x
  refine ⟨liftIso (A := C.B) (B := D.B) hC hD (e.galoisDescendIso he).symm, ?_⟩
  intro T a x
  change _ = C.e.toFun (c.test a)
    (ptsFK C.B.G T (x ≫ (e.galoisDescendIso he).hom.hom.hom))
  rw [e.comp_galoisDescendIso_hom he a x]
  exact (comparison_apply c C D a x).symm

private theorem compares_sc (hA : IsDerivedSubgroup (A.π ≫ A.d))
    {l : ComponentLocalization C.B D.B} (h : Compares c C D l)
    {T : Over (Spec (CommRingCat.of K))} (a : T ⟶ barSpec K) (x : T ⟶ D.B.sc.X) :
    ptsFK A.sc T (D.s.toFun a x) = C.s.toFun (c.test a) (l.forgetSC x) := by
  have hm : Mono (A.π ≫ A.d).hom.hom := hA.isRepresentedBy.1
  apply (cancel_mono (A.π ≫ A.d).hom.hom).mp
  change A.project _ = A.project _
  rw [← change_project, D.lift, h, forget_project, C.lift]

variable {p' : Cochain A} {q' : Cochain (baseComponent A K)}
  (C' : PureChart A p') (D' : PureChart (baseComponent A K) q')

private theorem compares_relative (hA : IsDerivedSubgroup (A.π ≫ A.d))
    {l : ComponentLocalization C.B D.B} (h : Compares c C D l)
    (hp : Matches c p q) (hp' : Matches c p' q') (σ : Field.absoluteGaloisGroup K) :
    l.forgetSC (D.relative D' σ) = c.embed ≫ C.relative C' (c.res σ) := by
  apply (C.s.toFun (c.test (𝟙 _))).injective
  rw [← compares_sc c C D hA h, PureChart.relative_apply, map_mul, map_inv, hp σ, hp' σ]
  have hn := C.s.naturality c.embed (𝟙 _) (C.relative C' (c.res σ))
  rw [Category.comp_id, PureChart.relative_apply, MonObj.comp_mul, GrpObj.comp_inv] at hn
  rw [ClosureMap.test, CategoryTheory.Functor.map_id, Category.id_comp]
  exact hn.symm

private theorem compares_pair {l : ComponentLocalization C.B D.B}
    {l' : ComponentLocalization C'.B D'.B} (h : Compares c C D l) (h' : Compares c C' D' l')
    {T : Over (Spec (CommRingCat.of K))} (a : T ⟶ barSpec K) (x : T ⟶ D'.B.G.X) :
    l.forget ((PureChart.compare D.e D'.e).toFun a x) =
      (PureChart.compare C.e C'.e).toFun (c.test a) (l'.forget x) := by
  apply (C.e.toFun (c.test a)).injective
  rw [← h]
  change ptsFK A.G T (D.e.toFun a ((D.e.toFun a).symm (D'.e.toFun a x))) =
    C.e.toFun (c.test a) ((C.e.toFun (c.test a)).symm (C'.e.toFun (c.test a) (l'.forget x)))
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, h']

/-- The map of indices need not be injective. Each global representative can be
adjusted separately before comparing the two frames. -/
def localization {I J : Type} [Finite I] [Finite J]
    (hA : IsDerivedSubgroup (A.π ≫ A.d))
    (R : Representatives A I) (S : Representatives (baseComponent A K) J)
    (L : ∀ i, PureChart A (R.p i)) (M : ∀ j, PureChart (baseComponent A K) (S.p j))
    (k : I → J) (t : I → (barSpec F ⟶ A.sc.X))
    (ht : ∀ i, Matches c (adjust (R.p i) (t i)) (S.p (k i)))
    (l : ∀ i, ComponentLocalization (L i).B (M (k i)).B)
    (hl : ∀ i, Compares c (adjustChart (L i) (t i)) (M (k i)) (l i)) :
    Localization (R.family L).toMultipleGroup (S.family M).toMultipleGroup where
  closure := c
  index := k
  component := l
  compatible := by
    refine ⟨_, adjust_equivalent R.cocycle L t, _, S.frame_mem M, ?_, ?_⟩
    · intro i j T a x
      exact compares_pair c _ _ _ _ (hl i) (hl j) a x
    · intro i j σ
      exact compares_relative c _ _ (adjustChart (L j) (t j)) (M (k j)) hA (hl i)
        (ht i) (ht j) σ

end Langlands.Stabilization.Geometric.Descent.PureFamily
