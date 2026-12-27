import Langlands.Stabilization.Geometric.UnipotentIntegralUnit
import Langlands.Stabilization.Geometric.UnipotentMeasuredLevels

/-! # Agreement of adelic levels at the added places -/

noncomputable section
open Filter Langlands.Global Langlands.Global.AdelicGroupPoints
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {V : Finset (Place F)} {K : ∀ i, Levels (G.component i).G}

namespace GlobalKGroup

/-- Every unrestricted tuple in the chosen subgroups gives an adelic point. -/
def LevelProduct (G : GlobalKGroup F) (K : ∀ i, Levels (G.component i).G) : Prop :=
  ∀ i (x : ∀ v, PlaceGroupPoints F (G.component i).G v), (∀ v, x v ∈ K i v) →
    ∃ a : AdelicGroupPoints F (G.component i).G, ∀ v, atPlace F _ v a = x v

/-- The product condition detects departures from the distinguished
integral subgroups, even when the departures vary from place to place. -/
theorem levelProduct_iff : G.LevelProduct K ↔
    ∀ i, ∀ᶠ v in cofinite, K i v ≤ G.integralLevels i v := by
  constructor
  · intro h i
    have select (v : Place F) : ∃ x ∈ K i v, x ∈ G.integralLevels i v →
        K i v ≤ G.integralLevels i v := by
      by_cases hl : K i v ≤ G.integralLevels i v
      · exact ⟨1,(K i v).one_mem,fun _ => hl⟩
      · obtain ⟨x,hx,hn⟩ := Set.not_subset.mp hl
        exact ⟨x,hx,fun hc => (hn hc).elim⟩
    choose x hx he using select
    exact ((G.restricted_integralLevels i x).mp (h i x hx)).mono he
  · intro h i x hx
    exact (G.restricted_integralLevels i x).mpr ((h i).mono fun v hv => hv (hx v))

theorem integral_product : G.LevelProduct G.integralLevels :=
  levelProduct_iff.mpr (fun _ => Eventually.of_forall fun _ => le_rfl)

end GlobalKGroup

namespace UnipotentSeries.RawSource

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} {T : GeometricTests ζ V}
    {D : DistributionBasis ζ V T} {C : CoefficientFamilies.{u,v,w,r} D}
    {a : RawInvariant ζ V} (h : RawSource C K a)
include h

theorem unramified : ζ.TrivialOnBoundedOutside V := by
  cases h with
  | kernel _ _ _ hb _ => exact hb

theorem contains : ∀ i, ∀ᶠ v in cofinite, G.integralLevels i v ≤ K i v := by
  cases h with
  | kernel _ _ hl _ _ => exact hl

theorem agreement_iff : G.LevelProduct K ↔
    ∀ᶠ v in cofinite, ∀ i, K i v = G.integralLevels i v := by
  let : Finite G.Index := G.finite
  rw [GlobalKGroup.levelProduct_iff, eventually_all]
  exact forall_congr' fun i => ⟨fun he => (he.and (h.contains i)).mono fun _ p =>
    le_antisymm p.1 p.2, fun he => he.mono fun _ e => e.le⟩

/-- Alternatively, hyperspeciality of the distinguished subgroups at
almost all places forces agreement by maximal compactness. -/
theorem product_of_hyperspecial (S : Finset (Place F))
    (hs : ∀ i, HyperspecialOutside S (G.integralLevels i)) : G.LevelProduct K := by
  have hk : ∀ i, HyperspecialOutside V (K i) := by
    cases h with
    | kernel _ hc _ _ _ => exact hc
  refine GlobalKGroup.levelProduct_iff.mpr fun i => eventually_place_of_finite F ?_
  filter_upwards [Sum.inr_injective.tendsto_cofinite.eventually (h.contains i),
    Sum.inr_injective.tendsto_cofinite.eventually S.eventually_cofinite_notMem,
    Sum.inr_injective.tendsto_cofinite.eventually V.eventually_cofinite_notMem] with q he hq hv
  let := (G.component i).reductive.isAffineHom
  let := AlgebraicGeometry.isAffine_of_isAffineHom (G.component i).G.X.hom
  exact ((hs i q hq).maximalCompact.2 _ (hk i q hv).maximalCompact.1 he).le

end UnipotentSeries.RawSource

namespace CoefficientSystem.Resolved.RawFamilies

variable [DecidableEq (Place F)] {A : CoefficientCase.{u,v,w,r} F} {C : CoefficientSystem.{u,v,w,r} F}
    {X : C.Resolved} (H : X.RawFamilies) (ha : A ∈ X.cases)

/-- Agreement on each component and at every newly included place. -/
def IntegralAt (S : Finset (Place F)) : Prop :=
  ∀ i, ∀ v : ↥(S \ A.V), H.K ha i v.val = A.G.integralLevels i v.val

theorem almost_integral (hp : A.G.LevelProduct (H.K ha)) :
    ∀ᶠ q : FinitePlace F in cofinite, H.IntegralAt ha (insert (Sum.inr q) A.V) := by
  filter_upwards [Sum.inr_injective.tendsto_cofinite.eventually
    ((H.source ha).agreement_iff.mp hp)] with q hq
  intro i v
  obtain ⟨h,hv⟩ := Finset.mem_sdiff.mp v.property
  rw [(Finset.mem_insert.mp h).resolve_right hv]
  exact hq i

variable (L : X.LeviData A)

/-- A single cofinite domain suffices for the ambient group and all
proper Levis, allowing distinct choices of raw levels on each. -/
theorem almost_integral_levis (hp : A.G.LevelProduct (H.K ha))
    (hl : ∀ i, (L.L.levi i).M.G.LevelProduct (H.K (L.member i))) :
    ∀ᶠ q : FinitePlace F in cofinite,
      H.IntegralAt ha (insert (Sum.inr q) A.V) ∧
      ∀ i, H.IntegralAt (L.member i) (insert (Sum.inr q) A.V) := by
  let : Finite L.L.Index := L.L.finite
  refine (H.almost_integral ha hp).and (eventually_all.mpr fun i => ?_)
  have he := H.almost_integral (L.member i) (hl i)
  rw [(L.L.levi i).places] at he
  exact he

end CoefficientSystem.Resolved.RawFamilies
end Langlands.Stabilization.Geometric
