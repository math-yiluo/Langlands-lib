import Langlands.Stabilization.Geometric.FullHeckeOrbits

/-! # Restriction of stable classes from full Hecke products -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

universe u w
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests RegularOrbit StableShift LeviMeasuredPlaces

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {V : Finset (Place F)} {ζ : Z.Character}
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) {K : ArchCompact Z V}
    (frame : V → HaarFrame.{u}) (hζ : ζ.IsUnitary) {P : HaarFamily Z V}
    {D : LeviMeasuredPlaces.{u,w} ζ K} (h : D.CoversRegular)
    (hP : P.RegularImages ζ) {δ : ζ.RegularStableClass V} (R : ∀ i, P.Fibre i)
    (hR : ∀ i, Occurs δ i (R i).point)

/-- Character of the tuple of shifts from the reference representatives. -/
def fibreCharacter (ζ : Z.Character) (R : ∀ i, P.Fibre i) : ℂˣ :=
  ζ.onPlaces V fun i => offset (Z.localTorus i.val) (R i).point

include hP hR in
theorem heckeRows_fibres (f : (heckeProducts ζ hV K).space) :
    P.heckeRows h hV f (componentsOf δ) =
      (fibreCharacter ζ R : ℂ) * stableIntegrals hV K frame hζ P f R := by
  let L := (LinearMap.proj (componentsOf δ)).comp (P.heckeRows h hV)
  let M := (LinearMap.proj R).comp (stableIntegrals hV K frame hζ P)
  suffices he : L = (fibreCharacter ζ R : ℂ) • M from LinearMap.congr_fun he f
  apply ProductEvaluation.ext_products (p := orbitalProduct (heckeProducts ζ hV K).r)
    (P := fun _ => True)
  intro g _
  let a := D.places.fromHecke
  change tensorRows (P.projectionRows h)
    ((heckeProducts ζ hV K).measuredValues D a ((heckeProducts ζ hV K).prod g)) (componentsOf δ) =
    (fibreCharacter ζ R : ℂ) * stableIntegrals hV K frame hζ P ((heckeProducts ζ hV K).prod g) R
  rw [FullTestProducts.measuredValues_prod, tensorRows_product (P.projectionRows h)
    (fun i q => (D.places.tests i).orbital q (a i (g i))), stableIntegrals_prod]
  change _ = ((∏ i : V, ζ.localCharacter i.val (offset (Z.localTorus i.val) (R i).point) : ℂˣ) : ℂ) * _
  rw [Units.coe_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (P.projectionTests h i).orbital (componentsOf δ i) (a i (g i)) = _
  have he : D.places.embed i (a i (g i)) = (g i).val :=
    LinearMap.congr_fun (D.places.embed_fromHecke i) (g i)
  rw [← projectionIntegral_eq hP i _ hV h, he]
  exact projection_sum hP hV i (hR i) (R i).reps (R i).compatible (g i).property.1

variable {hV} {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight Z).2.2.2 V) K)}
    (N : B.RegularNormalization) (hw : P.OnLifts N)

include hw hR in
theorem restrict_fibre_value (f : (heckeProducts ζ hV K).space) :
    (fibreCharacter ζ R : ℂ) * stableIntegrals hV K frame hζ P f R =
      (ζ.onPlaces V (N.lifts δ).centralOffset : ℂ) * (basisScale N δ : ℂ) *
        B.regularStableSum δ ((heckeProducts ζ hV K).restrict f) := by
  have hc := measuredPlaces_cover K frame hζ
  rw [← heckeRows_fibres hV frame hζ hc (P.regularImages N hw) R hR,
    P.heckeRows_components hc N hw,P.multiplier_eq hc N hw,Units.val_mul]

include hw in
theorem coherent_value (b : ↥δ.orbits) (he : ∀ i, (R i).point = (N.lifts δ).localPoint b i)
    (f : (heckeProducts ζ hV K).space) :
    stableIntegrals hV K frame hζ P f R = (basisScale N δ : ℂ) *
      B.regularStableSum δ ((heckeProducts ζ hV K).restrict f) := by
  have hc : fibreCharacter ζ R = ζ.onPlaces V (N.lifts δ).centralOffset := by
    unfold fibreCharacter
    congr 1
    funext i
    rw [he, DistributionBasis.RegularLifts.offset_localPoint]
  have hr (i : V) : Occurs δ i (R i).point := by rw [he]; exact (N.lifts δ).occurs b i
  have H := restrict_fibre_value frame hζ R hr N hw f
  rw [hc,mul_assoc] at H
  exact mul_left_cancel₀ (Units.ne_zero _) H

include hw in
theorem restricted_kernel_iff (f : (heckeProducts ζ hV K).space) :
    (heckeProducts ζ hV K).restrict f ∈ B.stablyNull ↔
      ∀ (δ : ζ.RegularStableClass V) (R : ∀ i, P.Fibre i), (∀ i, Occurs δ i (R i).point) →
        stableIntegrals hV K frame hζ P f R = 0 := by
  rw [N.kernel, DistributionBasis.mem_regularStableKernel]
  constructor
  · intro hf δ R hr
    have he := restrict_fibre_value frame hζ R hr N hw f
    rw [hf δ,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (Units.ne_zero _)
  intro hf δ
  obtain ⟨b,hb⟩ := δ.nonempty
  let c : ↥δ.orbits := ⟨b,hb⟩
  choose r hr using fun i => P.fibre_of_occurs (P.regularImages N hw) hV ((N.lifts δ).occurs c i)
  have he := hf δ r (fun i => by rw [hr]; exact (N.lifts δ).occurs c i)
  rw [coherent_value frame hζ r N hw c hr] at he
  exact (mul_eq_zero.mp he).resolve_left (Units.ne_zero _)

include hw in
theorem restrict_unstable : LinearMap.ker (stableIntegrals hV K frame hζ P) ≤
    B.stablyNull.comap (heckeProducts ζ hV K).restrict := by
  intro f hf
  exact (restricted_kernel_iff frame hζ N hw f).mpr fun _ R _ =>
    congrFun (LinearMap.mem_ker.mp hf) R

/-- Restriction on stable orbital quotients. -/
def restrictStable (hw : P.OnLifts N) :
    ((heckeProducts ζ hV K).space ⧸ LinearMap.ker (stableIntegrals hV K frame hζ P)) →ₗ[ℂ]
      ((hecke ζ V hV ((centralHeight Z).2.2.2 V) K).space ⧸ B.stablyNull) :=
  (LinearMap.ker (stableIntegrals hV K frame hζ P)).mapQ B.stablyNull
    (heckeProducts ζ hV K).restrict (restrict_unstable frame hζ N hw)

theorem restrictStable_mk (f : (heckeProducts ζ hV K).space) :
    restrictStable frame hζ N hw ((LinearMap.ker (stableIntegrals hV K frame hζ P)).mkQ f) =
      B.stablyNull.mkQ ((heckeProducts ζ hV K).restrict f) := rfl

/-- Applies to all stable basis distributions, including singular ones. -/
theorem stable_basis_restrict (b : ↥B.Δ) (f : (heckeProducts ζ hV K).space) :
    B.stablyNull.liftQ (B.endoscopic b.val) b.property
      (restrictStable frame hζ N hw ((LinearMap.ker (stableIntegrals hV K frame hζ P)).mkQ f)) =
      B.endoscopic b.val ((heckeProducts ζ hV K).restrict f) := rfl

end Langlands.Stabilization.Geometric.HaarFamily
