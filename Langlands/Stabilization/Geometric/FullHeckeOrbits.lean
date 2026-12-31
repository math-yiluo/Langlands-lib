import Langlands.Stabilization.Geometric.FullHeckeProducts
import Langlands.Stabilization.Geometric.RegularStableProducts

/-! # Measured classes of the Hecke product span and restriction of stable readings -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical CategoryTheory.MonObj Pointwise

universe u w
namespace Langlands.Stabilization.Geometric
open GeometricTests OrbitalLift RegularOrbit LeviMeasuredPlaces
attribute [local instance] Component.pointTopology partTopology domainTopology

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {V : Finset (Place F)} {ζ : Z.Character}
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) {K : ArchCompact Z V}

namespace GeometricTests

theorem compact_component (f : ∀ i, Factors ζ K i) (j : G.Indices V) :
    HasCompactSupportModulo (Z.embedAt V j).range
      (fun x : G.ComponentPoints V j => ∏ i : V, (f i).val ⟨j i,x i⟩) := by
  choose B hB hs using fun i : V => (f i).property.2 (j i)
  refine ⟨_,isCompact_univ_pi hB,?_⟩
  intro x hx
  have h (i : V) : ∃ z : Z.LocalPoints i.val, ∃ y ∈ B i,
      rationalPoints.map ((Z.localTorus i.val).embed (j i)) z * y = x i := by
    have hm : x i ∈ tsupport (fun a => (f i).val ⟨j i,a⟩) := by
      have hp : Function.support (fun y : G.ComponentPoints V j => ∏ k : V, (f k).val ⟨j k,y k⟩) ⊆
          (fun y : G.ComponentPoints V j => y i) ⁻¹' tsupport (fun a => (f i).val ⟨j i,a⟩) := by
        intro y hy
        exact subset_tsupport _ fun he => hy (Finset.prod_eq_zero (Finset.mem_univ i) he)
      exact closure_minimal hp ((isClosed_tsupport _).preimage (continuous_apply i)) hx
    obtain ⟨_,⟨z,rfl⟩,y,hy,e⟩ := Set.mem_mul.mp (hs i hm)
    exact ⟨z,y,hy,e⟩
  choose z y hy e using h
  exact ⟨_,⟨z,rfl⟩,y,fun i _ => hy i,funext e⟩

include hV in
theorem almostCompact_hecke (f : ∀ i, Factors ζ K i) :
    onComponents G V ((heckeProducts ζ hV K).prod f).val ∈ almostCompact ζ K := by
  apply mem_almostCompact.mpr
  intro j
  let r := fun i : V => localPart G j i (f i).val
  have hr (i : V) : OrdinaryFactor ζ K j i (r i) := localHecke_ordinary j (f i).property
  refine ⟨?_,K.regular_prod (G.indices V j) r (fun i => (f i).property.1.regular _),
    G.product_finiteSmooth j V r (fun v hv => (hr ⟨.inr v,hv⟩).level),?_⟩
  · intro x z
    change (∏ i : V, r i (rationalPoints.map
      ((Z.localTorus i.val).embed (G.indices V j i)) (z i) * x i)) =
      ((∏ i : V, ζ.localCharacter i.val (z i) : ℂˣ) : ℂ)⁻¹ * ∏ i : V, r i (x i)
    rw [Units.coe_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (hr i).central _ _
  obtain ⟨s⟩ := Z.heightLift_nonempty j hV
  exact s.support Z j (heightSupport_of_compact (compact_component f (G.indices V j)))

theorem hecke_support (f : (heckeProducts ζ hV K).space) :
    onComponents G V f.val ∈ almostCompact ζ K := by
  suffices h : (heckeProducts ζ hV K).space ≤ (almostCompact ζ K).comap (onComponents G V) from
    h f.property
  exact products_le.mpr fun g _ => almostCompact_hecke hV g

end GeometricTests

namespace LeviMeasuredPlaces
variable (D : LeviMeasuredPlaces.{u,w} ζ K)

/-- Regroup the local components into tuples, keeping all heights. -/
def heckeFull : (heckeProducts ζ hV K).space →ₗ[ℂ] D.fullSpace :=
  ((onComponents G V).comp (heckeProducts ζ hV K).space.subtype).codRestrict _ fun f =>
    ⟨hecke_support hV f, fun q => ((heckeProducts ζ hV K).measuredValues_integral D
      D.places.fromHecke D.places.embed_fromHecke q f).1⟩

theorem heckeFull_injective : Function.Injective (D.heckeFull hV) := fun _ _ h =>
  Subtype.ext (onComponents_injective G V (congrArg Subtype.val h))

theorem heckeFull_restrict (f : (heckeProducts ζ hV K).space) :
    D.restrictHeight (D.heckeFull hV f) = ((heckeProducts ζ hV K).restrict f).val := rfl

theorem heckeFull_values (f : (heckeProducts ζ hV K).space) (frame : HaarFrame.{u}) :
    regularValues (D.fullTests frame) ((D.fullTests frame).classOf (D.heckeFull hV f)) =
      (heckeProducts ζ hV K).measuredValues D D.places.fromHecke f := by
  funext q
  exact ((heckeProducts ζ hV K).measuredValues_integral D D.places.fromHecke
    D.places.embed_fromHecke q f).2

end LeviMeasuredPlaces

namespace HaarFamily
variable {hV} {D : LeviMeasuredPlaces.{u,w} ζ K} (P : HaarFamily Z V) (h : D.CoversRegular)
    {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight Z).2.2.2 V) K)}
    (N : B.RegularNormalization) (hw : P.OnLifts N)

abbrev heckeRows (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) :=
  (heckeProducts ζ hV K).rowReadings D D.places.fromHecke (P.projectionRows h)

theorem heckeRows_components (f : (heckeProducts ζ hV K).space) (δ : ζ.RegularStableClass V) :
    P.heckeRows h hV f (componentsOf δ) =
      (P.multiplier h N hw δ : ℂ) * B.regularStableSum δ ((heckeProducts ζ hV K).restrict f) := by
  let e := D.frame ⟨.inl (Classical.choice (inferInstance : Nonempty (InfinitePlace F))),hV _⟩
  have H := regularRows_stableSum (localChoices h) (localRatios h (P.weights D)) δ N e
    (admissible hV δ) (P.multiplier h N hw δ) ((P.factors D N h hw).choose_spec δ)
    (D.heckeFull hV f) ((heckeProducts ζ hV K).restrict f).property
  rw [D.heckeFull_values] at H
  refine Eq.trans ?_ H
  simp only [heckeRows, FullTestProducts.rowReadings, LinearMap.comp_apply, tensorRows,
    LinearMap.pi_apply, P.projectionRows_eq, localSum]

include hw in
theorem restrict_stablyNull_iff (f : (heckeProducts ζ hV K).space) :
    (heckeProducts ζ hV K).restrict f ∈ B.stablyNull ↔
      ∀ r, Joint r → P.heckeRows h hV f r = 0 := by
  rw [N.kernel, DistributionBasis.mem_regularStableKernel]
  constructor
  · intro hf r hr
    obtain ⟨δ,rfl⟩ := joint_surjective hV r hr
    rw [P.heckeRows_components h N hw,hf δ,mul_zero]
  intro hf δ
  have he := hf _ (joint_components δ)
  rw [P.heckeRows_components h N hw] at he
  exact (mul_eq_zero.mp he).resolve_left (Units.ne_zero _)

end HaarFamily
end Langlands.Stabilization.Geometric
