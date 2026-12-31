import Langlands.GroupScheme.InnerDerivedCoverStatement
import Langlands.GroupScheme.AlgebraicFundamentalGroupCorootTransport
import Langlands.GroupScheme.SimplyConnected.CoverComparison
import Langlands.GroupScheme.LocalGroupIsoBorelRefinement
import Langlands.GroupScheme.CentralSurjection.DerivedMap
import Langlands.GroupScheme.Adjoint.ExistenceProof
import Langlands.GroupScheme.CentralIsogeny.FiniteGaloisCoefficientLift
import Langlands.GroupScheme.Dynamic.CentralKernelIndependence

/-! # Lifting an inner identification to the simply connected derived covers -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme
open GaloisCocycle
namespace InnerDerivedCover

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Squares
open LocalGroupIso
variable {S : Scheme.{u}} {U : Over S} {G H C C' : GroupScheme S}

/-- Compatibility on local points is exactly commutativity of the square on the cover. -/
private theorem square_iff (φ : LocalGroupIso G H U) (ψ : LocalGroupIso C C' U)
    (i : C ⟶ G) (j : C' ⟶ H) :
    (∀ {Z : Over S} (a : Z ⟶ U) (x : Z ⟶ C.X),
      ψ.toFun a x ≫ j.hom.hom = φ.toFun a (x ≫ i.hom.hom)) ↔
    ψ.toBaseChangeIso.hom ≫ (baseChange U.hom).map j =
      (baseChange U.hom).map i ≫ φ.toBaseChangeIso.hom := by
  constructor
  · intro h
    apply Grp.hom_ext
    let T := ((baseChange U.hom).obj C).X
    apply (baseChangePointsEquiv U.hom H T).injective
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom, baseChangePointsEquiv_comp,
      φ.toBaseChangeIso_hom_points]
    simpa only [Category.id_comp] using
      (show baseChangePointsEquiv U.hom C' T ((𝟙 T) ≫ ψ.toBaseChangeIso.hom.hom.hom) ≫
        j.hom.hom = φ.toFun (baseChangeTestPoint T)
          (baseChangePointsEquiv U.hom G T ((𝟙 T) ≫ ((baseChange U.hom).map i).hom.hom)) from by
        rw [ψ.toBaseChangeIso_hom_points, baseChangePointsEquiv_comp, h])
  · intro h Z a x
    obtain ⟨y, rfl⟩ := (coverPointsEquiv C a).surjective x
    rw [← ψ.toBaseChangeIso_coverPoints, ← coverPointsEquiv_comp,
      MulEquiv.symm_apply_apply, ← coverPointsEquiv_comp, ← φ.toBaseChangeIso_coverPoints,
      MulEquiv.symm_apply_apply, Category.assoc, Category.assoc, ← Grp.comp_hom_hom,
      ← Grp.comp_hom_hom, h]

end Squares

variable {k : Type u} [Field k]
  {G H D D' C C' : GroupScheme (Spec (CommRingCat.of k))}
  {d : D ⟶ G} {p : C ⟶ D} {d' : D' ⟶ H} {p' : C' ⟶ D'}

/-- A group isomorphism lifts uniquely to an isomorphism on derived covers. -/
private theorem lift_iso (h : IsSimplyConnectedDerivedCover d p)
    (h' : IsSimplyConnectedDerivedCover d' p') (e : G ≅ H) :
    ∃! f : C ≅ C', f.hom ≫ p' ≫ d' = (p ≫ d) ≫ e.hom := by
  have hr := (h.isDerivedSubgroup.comp_iso e).isRepresentedBy
  have hr' := h'.isDerivedSubgroup.isRepresentedBy
  let t : D ≅ D' := hr.isoOfIsRepresentedBy hr'
  have ht : t.hom ≫ d' = d ≫ e.hom := hr.isoOfIsRepresentedBy_hom_comp hr'
  refine ⟨h.isSimplyConnectedCover.isoOver h'.isSimplyConnectedCover t, ?_, ?_⟩
  · dsimp only
    rw [← Category.assoc, IsSimplyConnectedCover.isoOver_hom_comp, Category.assoc,
      ht, Category.assoc]
  · intro f hf
    apply Iso.ext
    apply h.isSimplyConnectedCover.hom_eq_isoOver h'.isSimplyConnectedCover t
    apply Grp.hom_ext
    apply hr'.1.right_cancellation
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, Category.assoc, hf,
      Category.assoc, Category.assoc, ht]

/-- The full derived cover maps onto the adjoint quotient by a central isogeny. -/
private theorem to_adjoint (h : IsSimplyConnectedDerivedCover d p)
    {A : GroupScheme (Spec (CommRingCat.of k))} {q : G ⟶ A} (hq : IsAdjointQuotient q) :
    IsCentralIsogeny ((p ≫ d) ≫ q) := by
  have hA := hq.isAdjoint.isSemisimple
  have hid : IsDerivedSubgroup (𝟙 A) :=
    ⟨(derivedSubgroup_total_admissible A).1,
      (SubgroupFunctor.range_id A).trans (semisimplePerfect k A hA).symm⟩
  have : Surjective q.hom.hom.left := hq.surjective
  have hD := h.isDerivedSubgroup.isCentralIsogeny_map hid q h.isConnectedReductive
    hA.isConnectedReductive hq.kernelCenter.isCentral
  have hd : d ≫ q = h.isDerivedSubgroup.map hid q := by
    simpa only [Category.comp_id] using (h.isDerivedSubgroup.map_comp hid q).symm
  rw [Category.assoc, hd]
  exact IsCentralIsogeny.comp_of_derivedSubgroup_eq_top
    (semisimplePerfect k C h.isSimplyConnectedCover.isSimplyConnected.isSemisimple)
    h.isSimplyConnectedCover.isCentralIsogeny hD

variable {E : Type u} [Field E] [Algebra k E]

set_option maxHeartbeats 800000 in
/-- On a field cover, the unique lift can be used on arbitrary test schemes. -/
private theorem lift_local (h : IsSimplyConnectedDerivedCover d p)
    (h' : IsSimplyConnectedDerivedCover d' p') (φ : LocalGroupIso G H (cover k E)) :
    ∃! ψ : LocalGroupIso C C' (cover k E),
      ∀ {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ cover k E) (x : Z ⟶ C.X),
        ψ.toFun a x ≫ (p' ≫ d').hom.hom = φ.toFun a (x ≫ (p ≫ d).hom.hom) := by
  obtain ⟨f, hf, hu⟩ := lift_iso (h.fieldBaseChange E) (h'.fieldBaseChange E) φ.toBaseChangeIso
  refine ⟨LocalGroupIso.ofBaseChangeIso f, ?_, ?_⟩
  · apply (square_iff φ _ _ _).mpr
    rw [LocalGroupIso.toBaseChangeIso_ofBaseChangeIso, Functor.map_comp, Functor.map_comp]
    exact hf
  · intro ψ hψ
    have he := (square_iff φ ψ (p ≫ d) (p' ≫ d')).mp hψ
    rw [Functor.map_comp, Functor.map_comp] at he
    have heq := hu ψ.toBaseChangeIso he
    rw [← heq, LocalGroupIso.ofBaseChangeIso_toBaseChangeIso]

/-- Uniqueness applied to a twist and to a refinement compares the two
maps even when the kernel of the cover is nontrivial. -/
private theorem lift_conjugation (h : IsSimplyConnectedDerivedCover d p)
    (h' : IsSimplyConnectedDerivedCover d' p') (φ : LocalGroupIso G H (cover k E))
    (ψ : LocalGroupIso C C' (cover k E))
    (hψ : ∀ {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ cover k E) (x : Z ⟶ C.X),
      ψ.toFun a x ≫ (p' ≫ d').hom.hom = φ.toFun a (x ≫ (p ≫ d).hom.hom))
    (σ : E ≃ₐ[k] E) (c : cover k E ⟶ C.X)
    (hc : ∀ {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ cover k E) (x : Z ⟶ G.X),
      φ.toFun a (((a ≫ c) ≫ (p ≫ d).hom.hom) * x * ((a ≫ c) ≫ (p ≫ d).hom.hom)⁻¹) =
        φ.toFun (a ≫ arrow k E σ) x) :
    ∀ {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ cover k E) (x : Z ⟶ C.X),
      ψ.toFun a ((a ≫ c) * x * (a ≫ c)⁻¹) = ψ.toFun (a ≫ arrow k E σ) x := by
  let b := arrow k E σ
  let θ := ψ.twist (AutomorphicAction.conjugation (𝟙 C)) c
  have he {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ cover k E) (x : Z ⟶ C.X) :
      θ.toFun a x = ψ.toFun a ((a ≫ c) * x * (a ≫ c)⁻¹) := by
    change ψ.toFun a ((AutomorphicAction.conjugation (𝟙 C)).act (a ≫ c) x) = _
    rw [AutomorphicAction.conjugation_act, Grp.id_hom_hom, Category.comp_id]
  have ht : θ = ψ.refine b := by
    apply (lift_local h h' (φ.refine b)).unique
    · intro Z a x
      rw [he, hψ, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, hc]
      rfl
    · intro Z a x
      exact hψ (a ≫ b) x
  intro Z a x
  rw [← he, ht]
  rfl

end InnerDerivedCover
open InnerDerivedCover

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
/-- Lift each conjugating point modulo the center on one finite Galois
refinement and use uniqueness to recover the discrepancy on the cover. -/
theorem innerDerivedCover : InnerDerivedCoverStatement.{u} := by
  intro k L _ _ _ _ _ _ G H D D' C C' d p d' p' h h' φ hφ
  obtain ⟨A, q, hq⟩ := adjointQuotientExistence k G h.isConnectedReductive
  have hπ := to_adjoint h hq
  choose g hg using hφ
  obtain ⟨E, _, _, fin, gal, _, _, hlift⟩ :=
    hπ.exists_finiteGalois_coefficient_lifts (L := L) (fun σ => g σ ≫ q.hom.hom)
  let r := coverMap k L E
  obtain ⟨ψ, hψ, _⟩ := lift_local h h' (φ.refine r)
  refine ⟨E, inferInstance, inferInstance, fin, gal, inferInstance, inferInstance,
    ψ, hψ, fun σ => ?_⟩
  obtain ⟨c, hc⟩ := hlift (σ.restrictNormal L)
  change c ≫ ((p ≫ d) ≫ q).hom.hom = r ≫ g (σ.restrictNormal L) ≫ q.hom.hom at hc
  rw [Grp.comp_hom_hom] at hc
  refine ⟨c, lift_conjugation h h' (φ.refine r) ψ hψ σ c ?_⟩
  intro Z a x
  have ha : ((a ≫ c) ≫ (p ≫ d).hom.hom) ≫ q.hom.hom =
      ((a ≫ r) ≫ g (σ.restrictNormal L)) ≫ q.hom.hom := by
    simp only [Category.assoc, hc]
  rw [conjugate_eq_of_comp_eq_of_central_kernel q hq.kernelCenter.isCentral ha]
  change φ.toFun (a ≫ r) _ = φ.toFun ((a ≫ arrow k E σ) ≫ coverMap k L E) x
  rw [hg, Category.assoc a (arrow k E σ), arrow_coverMap, Category.assoc a r]

end Langlands.GroupScheme
