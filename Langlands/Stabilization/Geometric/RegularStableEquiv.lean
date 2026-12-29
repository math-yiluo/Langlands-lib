import Langlands.Stabilization.Geometric.RegularStableBounds

/-! Comparison of projected stable quotient spaces with different measured systems. -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

universe u w w' w''
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests RegularOrbit LeviMeasuredPlaces LocalLeviTests

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {K : ArchCompact W V} {P : HaarFamily W V} (hP : P.RegularImages ζ)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    {D : LeviMeasuredPlaces.{u,w} ζ K} {E : LeviMeasuredPlaces.{u,w'} ζ K}
    (h : D.CoversRegular) (k : E.CoversRegular) (i : V)

/-- Change the measured system while retaining the represented function. -/
def changeSystem (hP : P.RegularImages ζ) (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (h : D.CoversRegular) (k : E.CoversRegular) (i : V) :
    (P.projectionTests h i).Q →ₗ[ℂ] (P.projectionTests k i).Q :=
  (P.projectionTests h i).kernel.liftQ
    ((P.projectionTests k i).classOf.comp (D.sameTests E i).toLinearMap) (by
      intro a ha
      rw [← Tests.ker_classOf, LinearMap.mem_ker, ← map_zero (P.projectionTests h i).classOf,
        (P.projectionTests h i).classOf_eq_iff] at ha
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
        ← map_zero (P.projectionTests k i).classOf, (P.projectionTests k i).classOf_eq_iff]
      intro r
      rw [projection_same hP i r hV h k,ha,map_zero,map_zero])

theorem changeSystem_eval (x : (P.projectionTests h i).Q) (r : StableProjection ζ V i) :
    (P.projectionTests k i).eval r (changeSystem hP hV h k i x) =
      (P.projectionTests h i).eval r x := by
  obtain ⟨a,rfl⟩ := (P.projectionTests h i).kernel.mkQ_surjective x
  exact projection_same hP i r hV h k a

theorem changeSystem_inverse :
    Function.LeftInverse (changeSystem hP hV k h i) (changeSystem hP hV h k i) := by
  intro x
  apply regularValues_injective
  funext r
  exact (changeSystem_eval hP hV k h i _ r).trans (changeSystem_eval hP hV h k i x r)

/-- The isomorphism of stable quotients induced by the identity on functions. -/
def systemEquiv (hP : P.RegularImages ζ) (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (h : D.CoversRegular) (k : E.CoversRegular) (i : V) :
    (P.projectionTests h i).Q ≃ₗ[ℂ] (P.projectionTests k i).Q :=
  LinearEquiv.ofLinearMap (changeSystem hP hV h k i) (changeSystem hP hV k h i)
    (LinearMap.ext (changeSystem_inverse hP hV k h i))
    (LinearMap.ext (changeSystem_inverse hP hV h k i))

theorem systemEquiv_class (a : (D.places.tests i).Test) :
    systemEquiv hP hV h k i ((P.projectionTests h i).classOf a) =
      (P.projectionTests k i).classOf (D.sameTests E i a) := rfl

theorem systemEquiv_values (x : (P.projectionTests h i).Q) :
    regularValues (P.projectionTests k i) (systemEquiv hP hV h k i x) =
      regularValues (P.projectionTests h i) x :=
  funext (changeSystem_eval hP hV h k i x)

theorem systemEquiv_evaluation {δ : ζ.RegularStableClass V}
    {p : (M.localGroup i.val).toMultipleGroup.points} (hp : Occurs δ i p)
    (x : (P.projectionTests h i).Q) :
    P.stableEvaluation i k hp (systemEquiv hP hV h k i x) = P.stableEvaluation i h hp x := by
  unfold stableEvaluation
  rw [LinearMap.smul_apply,LinearMap.smul_apply]
  exact congrArg (_ • ·) (changeSystem_eval hP hV h k i x (componentsOf δ i))

theorem systemEquiv_trans {C : LeviMeasuredPlaces.{u,w''} ζ K} (l : C.CoversRegular)
    (x : (P.projectionTests h i).Q) :
    systemEquiv hP hV k l i (systemEquiv hP hV h k i x) = systemEquiv hP hV h l i x := by
  apply regularValues_injective
  rw [systemEquiv_values,systemEquiv_values,systemEquiv_values]

variable (v : FinitePlace F) (hv : Sum.inr v ∈ V)
local notation "i₀" => (Subtype.mk (Sum.inr v) hv : V)

theorem systemEquiv_bounded (A : ∀ j, Set (Heights M v j)) (x : (P.projectionTests h i₀).Q) :
    P.bounded k v hv A (systemEquiv hP hV h k i₀ x) ↔ P.bounded h v hv A x := by
  unfold bounded
  simp only [systemEquiv_evaluation]

theorem systemEquiv_compact (x : (P.projectionTests h i).Q) :
    E.rowCompact (I := StableProjection ζ V) (P.projectionRows k) i (systemEquiv hP hV h k i x) ↔
    D.rowCompact (I := StableProjection ζ V) (P.projectionRows h) i x := by
  rcases i with ⟨a | t,ht⟩
  · exact iff_of_true (P.compact_arch k a ht _) (P.compact_arch h a ht _)
  rw [P.compact_iff k hV t ht,P.compact_iff h hV t ht]
  exact exists_congr fun A => and_congr_right fun _ => systemEquiv_bounded hP hV h k t ht A x

theorem systemEquiv_projected (l : GlobalLeviEmbedding M G) (x : (P.projectionTests h i).Q) :
    E.rowProjected (I := StableProjection ζ V) l (P.projectionRows k) i
      (systemEquiv hP hV h k i x) ↔
    D.rowProjected (I := StableProjection ζ V) l (P.projectionRows h) i x := by
  rcases i with ⟨a | t,ht⟩
  · constructor <;> rintro ⟨_,hx,_⟩ <;> exact False.elim hx
  rw [P.projected_iff k hV t ht l,P.projected_iff h hV t ht l]
  exact exists_congr fun A => and_congr_right fun _ => systemEquiv_bounded hP hV h k t ht _ x

end Langlands.Stabilization.Geometric.HaarFamily
