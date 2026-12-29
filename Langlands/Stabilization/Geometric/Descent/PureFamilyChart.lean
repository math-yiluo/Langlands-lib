import Langlands.Endoscopy.MW.PureFrame
import Langlands.Stabilization.Geometric.Descent.SingleComponent
import Langlands.GroupScheme.Derived.FieldBaseChangeAssembly
import Langlands.GroupScheme.Derived.IsomorphismFunctoriality
import Langlands.GroupScheme.Derived.RepresentabilityProof
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected
import Langlands.GroupScheme.LocalGroupIsoBaseChangeEquivalence
import Langlands.GroupScheme.LocalGroupIsoRefinement
import Langlands.GroupScheme.InnerCocycleDescent
import Langlands.GroupScheme.GaloisCocycleConstruction
import Langlands.GroupScheme.GaloisCocycleFiniteRecovery
import Langlands.GroupScheme.GaloisCocycleRefinement
import Langlands.GroupScheme.Rational.FiniteGaloisFormReductive

/-! # Pure charts for groups with simply connected derived group -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.MW

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.PureFamily

universe u

variable {F : Type u} [Field F] [CharZero F]

/-- Choose the actual simply connected derived group as its own cover. -/
def component {G D : GroupScheme (Spec (CommRingCat.of F))} {d : D ⟶ G}
    (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup d) (hD : IsSimplyConnected D) :
    Component F where
  G := G
  reductive := hG
  der := D
  d := d
  derived := hd
  sc := D
  π := 𝟙 D
  cover := (SingleComponent.ofSimplyConnected hD).cover

variable {A : Component F}

/-- A finite Galois cocycle whose inflation recovers the given cochain pointwise. -/
theorem finiteCocycle (p : Field.absoluteGaloisGroup F → (barSpec F ⟶ A.sc.X))
    (hp : Frame.IsCocycle A p) :
    ∃ (E : IntermediateField F (AlgebraicClosure F)) (_ : FiniteDimensional F E)
      (_ : IsGalois F E) (ξ : Cocycle A.sc (GaloisCocycle.cover F E)),
      ∀ σ : Field.absoluteGaloisGroup F,
        GaloisCocycle.value (ξ.refine (GaloisCocycle.coverMap F E (AlgebraicClosure F))) σ =
          p σ := by
  have h1 : p 1 = 1 := by
    have h := hp.2 1 1
    rw [one_mul, galArrow, GaloisCocycle.arrow_one, Category.id_comp] at h
    exact mul_eq_left.mp h.symm
  have hopen : IsOpen {σ | p σ = 1} := hp.1.isOpen_fiber 1
  obtain ⟨E, hfin, hn, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal F
    (AlgebraicClosure F) _).mp (hopen.mem_nhds h1)
  have hgal : IsGalois F E := IsGalois.mk
  have htriv : ∀ σ ∈ E.fixingSubgroup, p σ = 1 := fun _ h => hE h
  let : IsAffineHom A.sc.X.hom :=
    A.cover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  let : IsAffine A.sc.X.left := isAffine_of_isAffineHom A.sc.X.hom
  let q := GaloisCocycleFiniteRecovery.value A.sc p hp.2 E htriv
  have hq := GaloisCocycleFiniteRecovery.value_mul A.sc p hp.2 E htriv
  let ξ := GaloisCocycle.ofValues (k := F) (L := E) (G := A.sc) q hq
  refine ⟨E, hfin, hgal, ξ, fun σ => ?_⟩
  unfold ξ
  rw [GaloisCocycle.value_refine, GaloisCocycle.value_ofValues]
  exact GaloisCocycleFiniteRecovery.extend_value A.sc p hp.2 E htriv σ

private abbrev bc (F : Type u) [Field F] := GroupScheme.baseChange (barSpec F).hom

private theorem baseDerived (A : Component F) (hA : IsDerivedSubgroup (A.π ≫ A.d)) :
    IsDerivedSubgroup ((bc F).map (A.π ≫ A.d)) := by
  let : IsAffineHom A.G.X.hom := A.reductive.isAffineHom
  exact hA.baseChange_of_eq _ (derivedSubgroup_baseChange_eq_of_field _ _)

private theorem lift_chart {B : Component F}
    (hA : IsDerivedSubgroup (A.π ≫ A.d)) (hB : IsDerivedSubgroup (B.π ≫ B.d))
    (e : LocalGroupIso B.G A.G (barSpec F)) :
    ∃ s : LocalGroupIso B.sc A.sc (barSpec F),
      ∀ {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F) (x : T ⟶ B.sc.X),
        A.project (s.toFun a x) = e.toFun a (B.project x) := by
  let f := (baseDerived B hB).mapIso (baseDerived A hA) e.toBaseChangeIso
  have hf : f.hom ≫ (bc F).map (A.π ≫ A.d) =
      (bc F).map (B.π ≫ B.d) ≫ e.toBaseChangeIso.hom :=
    (baseDerived B hB).mapIso_hom_comp (baseDerived A hA) _
  refine ⟨LocalGroupIso.ofBaseChangeIso f, ?_⟩
  intro T a x
  let y := (LocalGroupIso.coverPointsEquiv B.sc a).symm x
  have hy : (LocalGroupIso.coverPointsEquiv B.G a).symm (B.project x) =
      y ≫ ((bc F).map (B.π ≫ B.d)).hom.hom := by
    apply (LocalGroupIso.coverPointsEquiv B.G a).injective
    rw [MulEquiv.apply_symm_apply, LocalGroupIso.coverPointsEquiv_comp]
    unfold y
    rw [MulEquiv.apply_symm_apply, Component.project]
  conv_rhs => rw [← LocalGroupIso.ofBaseChangeIso_toBaseChangeIso e]
  change LocalGroupIso.coverPointsEquiv A.sc a (y ≫ f.hom.hom.hom) ≫
      (A.π ≫ A.d).hom.hom =
    LocalGroupIso.coverPointsEquiv A.G a
      ((LocalGroupIso.coverPointsEquiv B.G a).symm (B.project x) ≫ e.toBaseChangeIso.hom.hom.hom)
  rw [hy, ← LocalGroupIso.coverPointsEquiv_comp, Category.assoc, Category.assoc,
    ← Grp.comp_hom_hom, hf, Grp.comp_hom_hom]

private theorem chart_of_inner {B : Component F}
    (hA : IsDerivedSubgroup (A.π ≫ A.d)) (hB : IsDerivedSubgroup (B.π ≫ B.d))
    (hπ : IsIso B.π)
    (p : Field.absoluteGaloisGroup F → (barSpec F ⟶ A.sc.X))
    (e : LocalGroupIso B.G A.G (barSpec F))
    (he : ∀ σ {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F) (x : T ⟶ B.G.X),
      e.toFun a x = MulAut.conj (A.project (a ≫ p σ)) (e.toFun (a ≫ galArrow σ) x)) :
    ∃ C : PureChart A p, IsIso C.B.π := by
  obtain ⟨s, hs⟩ := lift_chart (A := A) (B := B) hA hB e
  refine ⟨⟨B, e, s, hs, he, ?_⟩, hπ⟩
  intro σ T a x
  have hm : Mono (A.π ≫ A.d).hom.hom := hA.isRepresentedBy.1
  apply (cancel_mono (A.π ≫ A.d).hom.hom).mp
  change A.project (s.toFun a x) = A.project _
  rw [hs, he σ a, ← hs (a ≫ galArrow σ), MulAut.conj_apply, MulAut.conj_apply]
  unfold Component.project
  rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp]

/-- Realize every simply connected cocycle with its exact transition values. The
given projection is assumed to exhibit the full derived subgroup. -/
theorem exists_chart (hA : IsDerivedSubgroup (A.π ≫ A.d))
    (p : Field.absoluteGaloisGroup F → (barSpec F ⟶ A.sc.X))
    (hp : Frame.IsCocycle A p) : ∃ C : PureChart A p, IsIso C.B.π := by
  obtain ⟨E, hfin, hgal, ξ, hξ⟩ := finiteCocycle (A := A) p hp
  let V := GaloisCocycle.cover F E
  let r := GaloisCocycle.coverMap F E (AlgebraicClosure F)
  let ζ := ξ.map (A.π ≫ A.d)
  obtain ⟨hs, hf, _⟩ := fieldExtension_fpqc F E
  let : IsAffineHom A.G.X.hom := A.reductive.isAffineHom
  let : IsAffine V.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of E)))
  let : IsAffineHom ((GroupScheme.baseChange V.hom).obj A.G).X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd A.G.X.hom V.hom))
  have hAff : IsAffine ((GroupScheme.baseChange V.hom).obj A.G).X.left :=
    isAffine_of_isAffineHom ((GroupScheme.baseChange V.hom).obj A.G).X.hom
  let U := ζ.innerTwist hAff hf hs
  have hU : IsConnectedReductive U.obj :=
    finiteGaloisFormConnectedReductive F E A.G U.obj U.chart.symm A.reductive
  let : IsAffineHom U.obj.X.hom := hU.isAffineHom
  let : Smooth U.obj.X.hom := hU.smooth
  obtain ⟨D, d, _, _, hd⟩ := derivedSubgroupRepresentability F U.obj
  let e := U.chart.refine r
  have hd' : IsDerivedSubgroup ((bc F).map d) :=
    hd.baseChange_of_eq _ (derivedSubgroup_baseChange_eq_of_field _ _)
  have hD : IsSimplyConnected D :=
    (isSimplyConnected_fieldExtension_iff (K := AlgebraicClosure F) D).mp
      (IsSimplyConnected.of_iso (hd'.mapIso (baseDerived A hA) e.toBaseChangeIso)
        ((isSimplyConnected_fieldExtension_iff (K := AlgebraicClosure F) A.sc).mpr
          A.cover.isSimplyConnected))
  let B := component hU hd hD
  have hB : IsDerivedSubgroup (B.π ≫ B.d) := by
    change IsDerivedSubgroup (𝟙 D ≫ d)
    rwa [Category.id_comp]
  have hπ : IsIso B.π := inferInstanceAs (IsIso (𝟙 D))
  refine chart_of_inner (A := A) (B := B) hA hB hπ p e ?_
  intro σ T a x
  have hv : (ξ.refine r).toFun (𝟙 _) (galArrow σ) = p σ := hξ σ
  have hn := (ξ.refine r).naturality a (𝟙 _) (galArrow σ)
  rw [Category.comp_id, hv] at hn
  have hζ : ζ.toFun (a ≫ r) ((a ≫ galArrow σ) ≫ r) = A.project (a ≫ p σ) :=
    congrArg A.project hn
  change U.chart.toFun (a ≫ r) x =
    MulAut.conj (A.project (a ≫ p σ)) (U.chart.toFun ((a ≫ galArrow σ) ≫ r) x)
  rw [U.transition (a ≫ r) ((a ≫ galArrow σ) ≫ r), hζ, MulAut.conj_apply]
  group

end Langlands.Stabilization.Geometric.Descent.PureFamily
