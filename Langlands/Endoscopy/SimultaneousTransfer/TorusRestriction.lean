import Langlands.Endoscopy.SimultaneousTransfer.CentralizerTorus
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionBasic
import Langlands.GroupScheme.Reductive.DominantMultipleCoefficients
import Langlands.GroupScheme.FiniteOrderStableTorusReduction

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.RegularModel.EnclosingTorus
open Langlands.GroupScheme
open private RegularModel.geometric_power from
  Langlands.Endoscopy.SimultaneousTransfer.CentralizerTorus

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {p : rationalPoints G} {m : RegularModel α p} (E : m.EnclosingTorus)

local notation "K" => AlgebraicClosure F
local notation "B" => GroupScheme.baseChange (toAlgebraicClosure F)
local notation "a" => adjointAt α p
local notation "j₀" => CommGroupScheme.groupHom E.j
local notation "TK" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (toAlgebraicClosure F)) E.T

/-- The action of the twisted adjoint automorphism restricted to the enclosing torus. -/
structure Restriction where
  f : E.T ⟶ E.T
  fac : CommGroupScheme.groupHom f ≫ E.t = E.t ≫ (a).hom

theorem geometric_direction (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α) :
    ∃ χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ (B).obj G,
      χ ≫ (B).map (a).hom = χ ∧ SubgroupFunctor.range ((B).map E.t) = Dynamic.centralizer χ := by
  obtain ⟨P, T', b, t', hp, e, d, hb, ht'⟩ := m.semisimple
  obtain ⟨k, hk, x, hx⟩ := RegularModel.geometric_power hα p
  obtain ⟨D⟩ := InvariantBorelDirection.exists_of_inner_power
    hG.baseChange_toAlgebraicClosure hp hb ht' hk hx
  refine ⟨D.cochar, D.fixed, ?_⟩
  have hr : (endomorphismFixedSubgroup ((B).mapIso (a)).hom).IsRepresentedBy
      ((B).map m.i) := by
    rw [Functor.mapIso_hom, FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
    exact m.represents.baseChange _
  have hle := (range_le_endomorphismFixedSubgroup_iff _ _).mpr D.fixed
  let z := hr.liftOfLE D.cochar hle
  have hz : z ≫ (B).map m.i = D.cochar := hr.liftOfLE_comp _ hle
  let χT := z ≫ (B).map (j₀)
  have hχT : χT ≫ (B).map E.t = D.cochar := by
    dsimp only [χT]
    rw [Category.assoc, ← Functor.map_comp, E.fac, hz]
  have hmax : IsMaximalTorus (T := TK) ((B).map E.t) :=
    isMaximalTorus_baseChange_of_torusCentralizer_eq K E.maximal.1 E.maximal.2.1
      (maximalTorusCentralizer F G hG E.T E.t E.maximal)
  have hsub : SubgroupFunctor.range ((B).map E.t) ≤ Dynamic.centralizer D.cochar := by
    rw [← maximalTorusCentralizer K _ hG.baseChange_toAlgebraicClosure (TK) _ hmax, ← hχT]
    exact torusCentralizer_le_dynamicCentralizer (T := TK) _ χT
  let r := D.torus.liftOfLE ((B).map E.t) hsub
  have hr' : r ≫ t' = (B).map E.t := D.torus.liftOfLE_comp _ hsub
  have : IsIso r := hmax.2.2 T' t' r hp.2.1.1 hp.2.1.2.1 hr'
  refine le_antisymm hsub ?_
  rw [← D.torus.2]
  exact SubgroupFunctor.range_le_of_factor (inv r) (by rw [← hr', IsIso.inv_hom_id_assoc])

theorem exists_restriction (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α) :
    Nonempty E.Restriction := by
  have : Mono E.t.hom.hom := E.maximal.2.1.mono_overHom
  obtain ⟨hsur, hflat, hqc⟩ := fieldExtension_fpqc F K
  obtain ⟨χ, hχ, he⟩ := E.geometric_direction hG hα
  have h : SubgroupFunctor.range (E.t ≫ (a).hom) ≤ SubgroupFunctor.range E.t := by
    apply SubgroupFunctor.le_range_of_baseChange_le (toAlgebraicClosure F) E.t
    rw [← SubgroupFunctor.range_baseChangeHom, ← SubgroupFunctor.range_baseChangeHom,
      Functor.map_comp, he]
    intro V x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [Grp.comp_hom_hom, ← Category.assoc]
    have hy := Dynamic.centralizer_le_comap χ ((B).map (a).hom) V
      (he ▸ SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
    rw [hχ] at hy
    exact hy
  have : Mono (E.t ≫ (a).hom).hom.hom := by rw [Grp.comp_hom_hom]; infer_instance
  obtain ⟨f, hf⟩ := SubgroupFunctor.exists_factor_of_range_le h
  exact ⟨⟨Additive.ofMul f, hf⟩⟩

theorem power_fixes (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α)
    {n : ℕ} (hn : GeometricallyInner (adjointPower α p n)) :
    E.t ≫ (adjointPower α p n).hom = E.t := by
  obtain ⟨hsur, hflat, hqc⟩ := fieldExtension_fpqc F K
  obtain ⟨χ, hχ, he⟩ := E.geometric_direction hG hα
  obtain ⟨x, hx⟩ := hn
  have hfix (k : ℕ) : χ ≫ (B).map (adjointPower α p k).hom = χ := by
    induction k with
    | zero =>
      rw [show (adjointPower α p 0).hom = 𝟙 _ from rfl, CategoryTheory.Functor.map_id, Category.comp_id]
    | succ k ih =>
      rw [show adjointPower α p (k+1) = adjointPower α p k ≪≫ (a) from
        Function.iterate_succ_apply' _ _ _, Iso.trans_hom, Functor.map_comp, ← Category.assoc, ih, hχ]
  have h := hfix n
  rw [← Functor.mapIso_hom, hx] at h
  have hm := DominantMultiple.mem_centralizer_of_comp_innerIso χ x h
  rw [← he] at hm
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hm
  apply hom_eq_of_baseChange (toAlgebraicClosure F)
  rw [Functor.map_comp, ← Functor.mapIso_hom, hx, ← hy, ← innerIso_hom_comp]
  exact (congrArg (fun f => f ≫ (B).map E.t)
    (FiniteOrderStableTorusReduction.innerIso_hom_eq_id_of_comm (TK) y)).trans (Category.id_comp _)

namespace Restriction
variable {E : m.EnclosingTorus} (R : E.Restriction)

def iter : ℕ → (E.T ⟶ E.T)
  | 0 => 𝟙 _
  | n+1 => iter n ≫ R.f

theorem iter_fac (n : ℕ) :
    CommGroupScheme.groupHom (R.iter n) ≫ E.t = E.t ≫ (adjointPower α p n).hom := by
  induction n with
  | zero => exact (Category.id_comp E.t).trans (Category.comp_id E.t).symm
  | succ n ih =>
    change (CommGroupScheme.groupHom (R.iter n) ≫ CommGroupScheme.groupHom R.f) ≫ E.t = _
    rw [Category.assoc, R.fac, ← Category.assoc, ih, Category.assoc,
      show adjointPower α p (n+1) = adjointPower α p n ≪≫ (a) from
        Function.iterate_succ_apply' _ _ _, Iso.trans_hom]

theorem iter_eq_id (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α)
    {n : ℕ} (hn : GeometricallyInner (adjointPower α p n)) : R.iter n = 𝟙 _ := by
  suffices he : CommGroupScheme.groupHom (R.iter n) = 𝟙 _ from congrArg Additive.ofMul he
  apply FiniteOrderStableTorusReduction.cancel_of_mono E.t E.maximal.2.1.mono_overHom
  rw [R.iter_fac, E.power_fixes hG hα hn, Category.id_comp]

theorem fixed (n : ℕ) : E.j ≫ R.iter n = E.j := by
  induction n with
  | zero => exact Category.comp_id E.j
  | succ n ih =>
    rw [iter, ← Category.assoc, ih]
    have hfix : m.i ≫ (a).hom = m.i :=
      (range_le_endomorphismFixedSubgroup_iff _ _).mp m.represents.2.le
    have he : (CommGroupScheme.groupHom E.j ≫ CommGroupScheme.groupHom R.f) =
        CommGroupScheme.groupHom E.j := by
      apply FiniteOrderStableTorusReduction.cancel_of_mono E.t E.maximal.2.1.mono_overHom
      rw [Category.assoc, R.fac, ← Category.assoc, E.fac, hfix]
    exact congrArg Additive.ofMul he

end Restriction
end Langlands.Endoscopy.SimultaneousTransfer.RegularModel.EnclosingTorus
