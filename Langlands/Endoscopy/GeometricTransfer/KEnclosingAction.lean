import Langlands.Endoscopy.SimultaneousTransfer.CentralizerTorus
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # The action of a strongly regular twisted element on its enclosing torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer
universe u
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {p : rationalPoints G} (m : RegularModel α p)
local notation "K" => AlgebraicClosure F
local notation "B" => GroupScheme.baseChange (toAlgebraicClosure F)

namespace EnclosingAction

open private geometric_power from Langlands.Endoscopy.SimultaneousTransfer.CentralizerTorus

/-- Over the algebraic closure all enclosing tori are the same centralizer
of a fixed regular cocharacter. -/
theorem geometric (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α) :
    ∃ χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ (B).obj G, ∀ E : m.EnclosingTorus,
      SubgroupFunctor.range ((B).map E.t) = Dynamic.centralizer χ := by
  obtain ⟨P, T, b, t, hp, e, d, hb, ht⟩ := m.semisimple
  obtain ⟨k, hk, x, hx⟩ := geometric_power hα p
  obtain ⟨D⟩ := InvariantBorelDirection.exists_of_inner_power
    hG.baseChange_toAlgebraicClosure hp hb ht hk hx
  refine ⟨D.cochar, fun E => ?_⟩
  have hr : (endomorphismFixedSubgroup ((B).mapIso (adjointAt α p)).hom).IsRepresentedBy
      ((B).map m.i) := by
    rw [Functor.mapIso_hom, FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
    exact m.represents.baseChange _
  have hle := (range_le_endomorphismFixedSubgroup_iff _ _).mpr D.fixed
  let χ := hr.liftOfLE D.cochar hle ≫ (B).map (CommGroupScheme.groupHom E.j)
  have hχ : χ ≫ (B).map E.t = D.cochar := by
    dsimp only [χ]
    rw [Category.assoc, ← Functor.map_comp, E.fac, hr.liftOfLE_comp]
  let TK := (CommGroupScheme.baseChange (toAlgebraicClosure F)).obj E.T
  have hmax : IsMaximalTorus (T := TK) ((B).map E.t) :=
    isMaximalTorus_baseChange_of_torusCentralizer_eq K E.maximal.1 E.maximal.2.1
      (maximalTorusCentralizer F G hG E.T E.t E.maximal)
  have hsub : SubgroupFunctor.range ((B).map E.t) ≤ Dynamic.centralizer D.cochar := by
    rw [← maximalTorusCentralizer K _ hG.baseChange_toAlgebraicClosure TK _ hmax, ← hχ]
    exact torusCentralizer_le_dynamicCentralizer (T := TK) _ χ
  refine le_antisymm hsub ?_
  let r := D.torus.liftOfLE ((B).map E.t) hsub
  have hr' : r ≫ t = (B).map E.t := D.torus.liftOfLE_comp _ hsub
  have : IsIso r := hmax.2.2 T t r hp.2.1.1 hp.2.1.2.1 hr'
  rw [← D.torus.2]
  exact SubgroupFunctor.range_le_of_factor (inv r) (by rw [← hr', IsIso.inv_hom_id_assoc])

theorem unique (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α)
    (E E' : m.EnclosingTorus) : SubgroupFunctor.range E.t ≤ SubgroupFunctor.range E'.t := by
  have : Mono E'.t.hom.hom := E'.maximal.2.1.mono_overHom
  obtain ⟨hsur, hflat, hqc⟩ := fieldExtension_fpqc F K
  apply SubgroupFunctor.le_range_of_baseChange_le (toAlgebraicClosure F) E'.t
  obtain ⟨χ, hχ⟩ := geometric m hG hα
  rw [← SubgroupFunctor.range_baseChangeHom, ← SubgroupFunctor.range_baseChangeHom, hχ E, hχ E']

/-- An automorphism of the enclosing torus obtained by restricting the twisted action. -/
structure Restriction (E : m.EnclosingTorus) where
  act : E.T.toGrp ≅ E.T.toGrp
  comm : act.hom ≫ E.t = E.t ≫ (adjointAt α p).hom

variable (E : m.EnclosingTorus)

theorem exists_restriction (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α) :
    Nonempty (Restriction m E) := by
  let a := adjointAt α p
  have hf : CommGroupScheme.groupHom E.j ≫ E.t ≫ a.hom = m.i := by
    rw [← Category.assoc, E.fac]
    exact (range_le_endomorphismFixedSubgroup_iff _ _).mp m.represents.2.le
  let E' : m.EnclosingTorus := ⟨E.T, E.t ≫ a.hom, E.maximal.comp_iso a, E.j, hf⟩
  have : Mono E.t.hom.hom := E.maximal.2.1.mono_overHom
  have : Mono E'.t.hom.hom := E'.maximal.2.1.mono_overHom
  obtain ⟨f, hf⟩ := SubgroupFunctor.exists_factor_of_range_le (unique m hG hα E' E)
  have : IsIso f := E'.maximal.2.2 E.T E.t f E.maximal.1 E.maximal.2.1 hf
  exact ⟨⟨asIso f, hf⟩⟩

theorem fixed (R : Restriction m E) :
    (endomorphismFixedSubgroup R.act.hom).IsRepresentedBy (CommGroupScheme.groupHom E.j) := by
  let j := CommGroupScheme.groupHom E.j
  have hj : j.hom.hom ≫ E.t.hom.hom = m.i.hom.hom :=
    congrArg (fun f => f.hom.hom) E.fac
  have ht : R.act.hom.hom.hom ≫ E.t.hom.hom = E.t.hom.hom ≫ (adjointAt α p).hom.hom.hom :=
    congrArg (fun f => f.hom.hom) R.comm
  have : Mono E.t.hom.hom := E.maximal.2.1.mono_overHom
  have : Mono (j.hom.hom ≫ E.t.hom.hom) := by rw [hj]; exact m.represents.1
  refine ⟨mono_of_mono j.hom.hom E.t.hom.hom, le_antisymm ?_ ?_⟩
  · apply (range_le_endomorphismFixedSubgroup_iff _ _).mpr
    apply hom_ext_points
    intro S x
    apply (cancel_mono E.t.hom.hom).mp
    change (x ≫ j.hom.hom ≫ R.act.hom.hom.hom) ≫ _ = (x ≫ j.hom.hom) ≫ _
    rw [Category.assoc, Category.assoc, ht, ← Category.assoc j.hom.hom, hj, Category.assoc, hj]
    exact congrArg (x ≫ ·) (show m.i.hom.hom ≫ (adjointAt α p).hom.hom.hom = m.i.hom.hom from
      congrArg (fun f => f.hom.hom) ((range_le_endomorphismFixedSubgroup_iff _ _).mp m.represents.2.le))
  · intro S x hx
    have h : x ≫ E.t.hom.hom ∈ (endomorphismFixedSubgroup (adjointAt α p).hom).carrier S := by
      rw [mem_endomorphismFixedSubgroup, Category.assoc, ← ht, ← Category.assoc,
        (mem_endomorphismFixedSubgroup _ _).mp hx]
    obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp (m.represents.2.ge S h)
    exact SubgroupFunctor.mem_range.mpr ⟨z, (cancel_mono E.t.hom.hom).mp (by
      change (z ≫ j.hom.hom) ≫ _ = _
      rw [Category.assoc, hj, hz])⟩

end EnclosingAction
end Langlands.Endoscopy.GeometricTransfer
