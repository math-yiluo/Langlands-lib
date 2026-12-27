import Langlands.Stabilization.Geometric.UnramifiedOrbitalRestriction
import Langlands.Stabilization.Geometric.OrbitalMeasureRestriction

/-! Reflection of orbital indices by products with measured bounded classes. -/

noncomputable section
open Langlands.Global Set
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent PlaceProjection OrbitalLift GlobalCentralTorus
attribute [local instance] Component.pointTopology GeometricTests.partTopology
  GlobalKGroup.pointBorel GlobalKGroup.points_borel GlobalKGroup.points_secondCountable

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {G Q : GlobalKGroup F} {V S : Finset (Place F)} {Z : GlobalCentralTorus G}
    {ζ : Z.Character} {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    {U : GeometricTests ζ S} {E : DistributionBasis ζ S U}

/-- Existence of a lift with a normalized, convergent orbital integral
for this individual orbital vector. -/
def DistributionBasis.MeasuredOrbit (E : DistributionBasis ζ S U) (d : ζ.OrbitalClass S) : Prop :=
  ∃ (j : G.Indices S) (x : Z.domain S j) (m : QuotientMeasure x) (a : ℂˣ),
    E.OrbitalRatio d m a

namespace GlobalCentralExtension

variable (q : GlobalCentralExtension G Q) {χ : q.globalKernel.Character}
    {T' : GeometricTests χ V} {D' : DistributionBasis χ V T'}
    {U' : GeometricTests χ S} {E' : DistributionBasis χ S U'}
    (P : UnramifiedProduct D' E') (ht : finiteHecke χ (S \ V) ≤ P.tests)

private theorem tensor_cut (f : T'.space) (g : finiteHecke χ (S \ V))
    (B : Set (Q.Points (S \ V))) (hb : IsClopen B) :
    (P.tensor f (Submodule.inclusion ht ⟨_,q.cut_mem hb g⟩)).val =
      ((DistributionBasis.OrbitalRatio.project q.globalKernel q
        (show S \ V ⊆ S from Finset.sdiff_subset)) ⁻¹' B).indicator
        (P.tensor f (Submodule.inclusion ht g)).val := by
  funext p
  rw [P.tensor_apply]
  let z := G.restrictPoints (V := S \ V) Finset.sdiff_subset
    (GeometricTests.forgetHeight q.globalKernel S p)
  by_cases hz : q.projectPoint z ∈ B
  · rw [indicator_of_mem (show p ∈ _ from hz), P.tensor_apply]
    exact congrArg (_ * ·) (indicator_of_mem (show z ∈ q.projectPoint ⁻¹' B from hz) g.val)
  · rw [indicator_of_notMem (show p ∉ _ from hz)]
    exact mul_eq_zero_of_right _ (indicator_of_notMem
      (show z ∉ q.projectPoint ⁻¹' B from hz) g.val)

theorem point_of_measured_product (hc : ConjugacyMeasureStatement.{u})
    (hχ : χ.TrivialOnBoundedOutside V)
    (e : D'.Γ) (k : q.globalKernel.unramifiedClasses V S) (d : χ.OrbitalClass S)
    (hm : q.BoundedOrbital k ((P.orbital k).comp (Submodule.inclusion ht)))
    (hd : E'.MeasuredOrbit d)
    (hp : P.pair e k = Finsupp.single (E'.orbital d) 1) :
    ∃ z ∈ d.val, (G.restrictPoints P.subset z).2 ∈ q.globalKernel.domain V
      (G.restrictPoints P.subset z).1 ∧ G.restrictPoints Finset.sdiff_subset z ∈ k.val := by
  have hw (v : ↥(S \ V)) := (Finset.mem_sdiff.mp v.property).2
  let := Q.points_zeroDimensional (W := S \ V) (fun w h => hw ⟨_,h⟩ (T'.arch w))
  obtain ⟨j,x,m,a,R⟩ := hd
  have hn := hm.nonzero hc T'.arch hw hχ (P.stabilizer hm.j)
  obtain ⟨f,hf⟩ : ∃ f : T'.space, D'.invariant e f ≠ 0 := by
    by_contra! hz
    exact (D'.A e.1).ne_zero e.2 (Subtype.ext (LinearMap.ext hz))
  obtain ⟨g,hg⟩ : ∃ g : finiteHecke χ (S \ V), P.orbital k (Submodule.inclusion ht g) ≠ 0 := by
    by_contra! hz
    exact hn (LinearMap.ext hz)
  let w : S \ V ⊆ S := Finset.sdiff_subset
  let Fg := P.tensor f (Submodule.inclusion ht g)
  have hy := (R.evaluation hc q w).meet (hm.evaluation hc) Fg g (D'.invariant e f)
    (q.quotientClass_measurable k) (mul_ne_zero hf hg) (by
      intro B hb
      let b : finiteHecke χ (S \ V) := ⟨_,q.cut_mem hb g⟩
      refine ⟨P.tensor f (Submodule.inclusion ht b), b, q.tensor_cut P ht f g B hb,rfl,?_⟩
      have eq := P.pair_apply e k f (Submodule.inclusion ht b)
      rw [hp,Finsupp.sum_single_index (by simp),one_mul] at eq
      exact eq)
  obtain ⟨y,hy,hnz⟩ := hy
  let p := (R.evaluation hc q w).point y
  let z := GeometricTests.forgetHeight q.globalKernel S p
  refine ⟨z,R.evaluation_mem hc q w y,?_,(q.mem_quotientClass k _).mp hy⟩
  by_contra h
  exact hnz (by
    change (P.tensor f (Submodule.inclusion ht g)).val p = 0
    rw [P.tensor_apply,dite_eq_right h,zero_mul])

end GlobalCentralExtension

namespace UnipotentSeries.RawSource

variable {C : CoefficientFamilies.{u,v,w,r} D} {K : ∀ i, Levels (G.component i).G}
    {a : RawInvariant ζ V}

theorem product_orbit (H : RawSource C K a) (hc : ConjugacyMeasureStatement.{u})
    (P : UnramifiedProduct D E) (ht : finiteHecke ζ (S \ V) ≤ P.tests)
    (e : D.Γ) (k : Z.unramifiedClasses V S) (d : ζ.OrbitalClass S)
    (M : MeasuredClass k ((P.orbital k).comp (Submodule.inclusion ht)))
    (hd : E.MeasuredOrbit d) (hp : P.pair e k = Finsupp.single (E.orbital d) 1) :
    ∃ c, P.productClass c k = d := by
  have hh : ∃ z ∈ d.val, (G.restrictPoints P.subset z).2 ∈ Z.domain V
      (G.restrictPoints P.subset z).1 ∧ G.restrictPoints Finset.sdiff_subset z ∈ k.val := by
    cases H with
    | @kernel Q q χ _ _ _ _ _ _ _ _ bounded _ =>
      exact q.point_of_measured_product P ht hc bounded e k d
        ⟨M.j,M.x,M.mem,M.m,M.scale,M.converges,M.integral⟩ hd hp
  obtain ⟨z,hz,hv,hw⟩ := hh
  obtain ⟨c,hm⟩ := exists_original_class P.subset T.arch T.center_mem d hz hv
  have h := P.productClass_mem c k z hm hw
  exact ⟨c,Subtype.ext ((Z.orbit_eq_of_point h).symm.trans (Z.orbit_eq_of_point hz))⟩

end UnipotentSeries.RawSource

namespace CoefficientSystem.Resolved.RawFamilies

variable {A : CoefficientCase.{u,v,w,r} F} {C : CoefficientSystem.{u,v,w,r} F}
    {X : C.Resolved} (H : X.RawFamilies) (ha : A ∈ X.cases)
    (hc : ConjugacyMeasureStatement.{u}) {Y : A.Enlargement S}
    (ht : finiteHecke A.ζ (S \ A.V) ≤ Y.P.tests)
    (M : ∀ k, MeasuredClass k ((Y.P.orbital k).comp (Submodule.inclusion ht)))

include H ha hc M in
theorem reflects_of_measures
    (hd : ∀ d, Y.D.orbital d ∉ Y.D.Γunip → Y.D.MeasuredOrbit d) : Y.ReflectsOrbital := by
  rintro e k ⟨d,he⟩ hu
  have h := (H.source ha).product_orbit hc Y.P ht e k d (M k) (hd d (by rwa [he]))
    (by rw [Y.I.pair_eq,he])
  obtain ⟨c,rfl⟩ := h
  have ep : Y.I.product (A.D.orbital c) k = Y.I.product e k :=
    Finsupp.single_left_injective (one_ne_zero : (1 : ℂ) ≠ 0)
      ((Y.I.pair_eq _ _).symm.trans (by rw [Y.P.pair_orbital,he]))
  exact ⟨c,(Prod.mk.inj (Y.I.product_injective
    (a₁ := (A.D.orbital c,k)) (a₂ := (e,k)) ep)).1⟩

include H ha hc M in
theorem remaining_of_measures (h : A.Z.RationalAdjustment A.V S)
    (hd : ∀ d, IsGlobalElliptic A.G S d.val → Y.D.orbital d ∉ Y.D.Γunip →
      Y.D.MeasuredOrbit d) : Y.RemainingElliptic := by
  intro e k d eq he hu
  obtain ⟨c,rfl⟩ := (H.source ha).product_orbit hc Y.P ht e k d (M k) (hd d he hu)
    (by rw [Y.I.pair_eq,eq])
  have hp := Y.elliptic_projection h c k he
  obtain ⟨i,x,_,_,_,hx,_⟩ := he
  refine ⟨⟨_,A.G.rationalAt S i x⟩,c,k,hx,?_⟩
  rw [Y.productClass_eq] at hx
  exact ⟨hx.1,hx.2,hp⟩

end CoefficientSystem.Resolved.RawFamilies
end Langlands.Stabilization.Geometric
