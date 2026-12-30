import Langlands.Endoscopy.GeometricTransfer.ArchOrbitLimits
import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyOrbital
import Langlands.Representation.RealReductive.CartanConjugationSections

/-! # Support of ordinary chamber coefficients at regular and singular bases -/

noncomputable section
open Filter Set Topology Classical MeasureTheory
open scoped Manifold ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.Cayley
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
open Langlands.QuotientIntegration SimultaneousTransfer ArchTest
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe q
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (H →ₗ[ℝ] ℂ)}
set_option maxHeartbeats 1200000

/-- Conjugation by the group of integration. -/
def orbit (R : RealReductiveGroup 𝔸 G) (a : R.zeroGroup) : Set R.zeroGroup :=
  {b | ∃ g : R.zeroGroup, g⁻¹ * a * g = b}

def relation (R : RealReductiveGroup 𝔸 G) : Set (R.zeroGroup × R.zeroGroup) :=
  {z | z.2 ∈ orbit R z.1}

theorem limits_invariant {Y : Type*} [TopologicalSpace Y] [T2Space Y] {τ : R.zeroGroup → Y}
    (hc : Continuous τ) (hi : ∀ a g, τ (g⁻¹ * a * g) = τ a) (a : R.zeroGroup) :
    orbitLimits (relation R) {a} ⊆ τ ⁻¹' {τ a} := by
  rw [← image_singleton]
  apply orbitLimits_subset hc
  rintro x y ⟨g, he⟩
  exact (congrArg τ he.symm).trans (hi x g)

section Regular
variable (hR : R.IsConnectedRealPoints) (hH : R.IsCartanSubalgebra H)
local notation "C" => R.cartanRegularConjugates H
include hR hH

/-- On the open set of regular conjugates, pairs of conjugates are the proper
image of pairs with equal Cartan coordinate. -/
private theorem closed_pairs :
    IsClosed (Prod.map Subtype.val Subtype.val ⁻¹' relation R : Set (C × C)) := by
  have : T2Space R.zeroGroup := R.isClosedEmbedding_zeroGroupToUnits.isEmbedding.t2Space
  let F := R.cartanConjOrbit hR hH
  let p := (C).restrictPreimage F
  let t : (F ⁻¹' C) → R.cartanSubgroup H := fun z => z.val.2
  have ht : Continuous t := continuous_snd.comp continuous_subtype_val
  have hp : IsProperMap p := R.isProperMap_cartanConjOrbit_regular hR hH
  have he : (Prod.map Subtype.val Subtype.val ⁻¹' relation R : Set (C × C)) =
      Prod.map p p '' {z | t z.1 = t z.2} := by
    ext z
    obtain ⟨a, b⟩ := z
    constructor
    · rintro ⟨g, hg⟩
      change g⁻¹ * a.val * g = b.val at hg
      obtain ⟨x, u, _, hx⟩ := a.property
      have ha : F (Quotient.mk _ x, u) = a.val := (R.cartanConjOrbit_mk hR hH x u).trans hx
      have hb : F (Quotient.mk _ (x * g), u) = b.val := by
        rw [← hg, ← hx]
        dsimp only [F]
        rw [R.cartanConjOrbit_mk]
        group
      have h1 : F (Quotient.mk _ x, u) ∈ C := ha.symm ▸ a.property
      have h2 : F (Quotient.mk _ (x * g), u) ∈ C := hb.symm ▸ b.property
      exact ⟨(⟨(Quotient.mk _ x, u), h1⟩, ⟨(Quotient.mk _ (x * g), u), h2⟩), rfl,
        Prod.ext (Subtype.ext ha) (Subtype.ext hb)⟩
    · rintro ⟨⟨⟨⟨q, u⟩, hq⟩, ⟨⟨r, v⟩, hr⟩⟩, ht', he⟩
      change u = v at ht'
      subst v
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      obtain ⟨y, rfl⟩ := Quotient.exists_rep r
      rw [← he]
      refine ⟨x⁻¹ * y, ?_⟩
      change (x⁻¹ * y)⁻¹ * F (Quotient.mk _ x, u) * (x⁻¹ * y) = F (Quotient.mk _ y, u)
      dsimp only [F]
      rw [R.cartanConjOrbit_mk, R.cartanConjOrbit_mk]
      group
  rw [he]
  exact (hp.prodMap hp).isClosedMap _ (isClosed_eq (ht.comp continuous_fst) (ht.comp continuous_snd))

theorem limits_eq_orbit {a : R.zeroGroup} (ha : a ∈ C) :
    orbitLimits (relation R) {a} = orbit R a := by
  refine Set.Subset.antisymm ?_ (fun b hb => ⟨a, rfl, subset_closure (show (a, b) ∈ relation R from hb)⟩)
  intro b hb
  have hd : R.weylDiscriminant (b : G) = R.weylDiscriminant (a : G) := by
    refine limits_invariant (R := R) (R.continuous_weylDiscriminant.comp continuous_subtype_val)
      (fun x g => ?_) a hb
    simpa only [Function.comp_apply, Subgroup.coe_inv, Subgroup.coe_mul, inv_inv] using
      R.weylDiscriminant_conj hR (g : G)⁻¹ (x : G)
  have hr : R.IsRegular (b : G) := hd.trans_ne (R.cartanRegularConjugates_subset_regular hR hH ha)
  obtain ⟨a', ha', hab⟩ := hb
  obtain rfl : a' = a := ha'
  have ho := R.isOpen_cartanRegularConjugates hR hH
  have hl : b ∈ closure C := by
    apply mem_closure_iff_nhds.mpr
    intro V hv
    obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, g, hg⟩ := mem_closure_iff_nhds.mp hab _
      (prod_mem_nhds (ho.mem_nhds ha) hv)
    obtain ⟨x, t, ht, hx⟩ := hu
    refine ⟨v, hv, x * g, t, ht, ?_⟩
    change g⁻¹ * u * g = v at hg
    change x⁻¹ * (t : R.zeroGroup) * x = u at hx
    rw [← hg, ← hx]
    group
  have hc : b ∈ C := by
    have h := R.isOpen_regularZeroGroup.isOpenMap_subtype_val.preimage_closure_subset_closure_preimage
      (s := C) (a := ⟨b, hr⟩) hl
    rw [(R.isClosed_cartanRegularConjugates_in_regular hR hH).closure_eq] at h
    exact h
  have hm := (ho.isOpenMap_subtype_val.prodMap ho.isOpenMap_subtype_val
    ).preimage_closure_subset_closure_preimage (s := relation R) (a := (⟨_, ha⟩, ⟨b, hc⟩)) hab
  rw [(closed_pairs hR hH).closure_eq] at hm
  exact hm

end Regular

local instance (hI : R.IsInnerType) :
    ChartedSpace (R.zeroReductive hI).lieAlgebra R.zeroGroup := (R.zeroReductive hI).expChartedSpace

local instance (hI : R.IsInnerType) :
    LieGroup 𝓘(ℝ, (R.zeroReductive hI).lieAlgebra) ∞ R.zeroGroup := (R.zeroReductive hI).lieGroup ∞

namespace RegularPoint
variable (R) (hI : R.IsInnerType)

/-- Underlying element at which the orbital integral is taken. -/
def base (p : RegularPoint R) : R.zeroGroup := p.chart.x.val.1

theorem onRelation :
    (zeroTests R hI).OnRelation (relation R) (base R) (form R hI) := by
  intro p f hf
  have hz : centralizingOrbitFunction (R.cartanSubgroup p.H) (base R p) f.val = 0 := by
    by_cases ha : R.cartanSubgroup p.H ≤ Subgroup.centralizer {base R p}
    · funext q
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      exact (centralizingOrbitFunction_mk ha f.val g).trans (hf _ ⟨g, rfl⟩)
    · simp [centralizingOrbitFunction, ha]
  unfold base at hz
  rw [form_apply, Source.normalized, cartanOrbitalIntegral, hz]
  simp only [Pi.zero_apply, integral_zero, mul_zero]

end RegularPoint

namespace Source
variable (T : Source R H P)

theorem base_tendsto (c : T.Cell) (v : T.directions c) :
    Tendsto (fun t : ℝ => RegularPoint.base R (T.regularIndex (t • v.val)))
      (𝓝[>] 0) (𝓝 (T.x.val.1 : R.zeroGroup)) := by
  let b (z : R.cartanZeroLieAlgebra H) := T.x * R.rhoCoverExp T.connected T.cartan T.pos z
  have hb : Continuous b := continuous_const.mul (R.continuous_rhoCoverExp T.connected T.cartan T.pos)
  have hz : b 0 = T.x := by simp only [b, rhoCoverExp_zero, mul_one]
  have hl := (hb.tendsto 0).comp (Source.tends v.val)
  rw [hz] at hl
  have hp : Continuous (fun y : R.rhoCover H P => (y.val.1 : R.zeroGroup)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  apply ((hp.tendsto T.x).comp hl).congr'
  filter_upwards [(T.tends_directions v).eventually (T.directions_regular c)] with t ht
  have hi : T.regularIndex (t • v.val) =
      (⟨H, P, {T with x := b (t • v.val)}, ht⟩ : RegularPoint R) := by
    dsimp only [regularIndex]
    rw [dite_eq_left ht]
  exact congrArg (RegularPoint.base R) hi.symm

variable (hI : R.IsInnerType) (l : HaarFrame.{q}) (c : T.Cell) (v : T.directions c)

/-- Distributions from the actual discriminant-normalized Cartan integrals. -/
def orbitalRay : (RegularPoint.orbital R hI l).Ray :=
  ((T.orbitalRows hI l).chamber c).ray v

theorem orbitalRay_over :
    (T.orbitalRay hI l c v).Over (orbitLimits (relation R) {(T.x.val.1 : R.zeroGroup)}) := by
  refine (RegularPoint.onRelation R hI).over source_compactImage isCompact_singleton
    (l := l) (T.orbitalRay hI l c v) ?_
  rw [nhdsSet_singleton]
  exact T.base_tendsto c v

theorem supported_invariant {Y : Type*} [TopologicalSpace Y] [T2Space Y] {τ : R.zeroGroup → Y}
    (hc : Continuous τ) (hi : ∀ a g, τ (g⁻¹ * a * g) = τ a) (n : ℕ) :
    (T.orbitalRay hI l c v).read n ∈ (RegularPoint.orbital R hI l).supported
      (τ ⁻¹' {τ T.x.val.1}) :=
  (T.orbitalRay hI l c v).supported
    ((T.orbitalRay_over hI l c v).mono (limits_invariant hc hi _)) n

theorem geometric_regular (hx : T.x ∈ R.rhoCoverRegularSet H P) (n : ℕ) :
    (T.orbitalRay hI l c v).read n ∈ (RegularPoint.orbital R hI l).geomAt
      (orbit R) (orbit R T.x.val.1) := by
  have ha : (T.x.val.1 : R.zeroGroup) ∈ R.cartanRegularConjugates H :=
    ⟨1, T.x.val.1, isRegular_of_mem_rhoCoverRegularSet T.connected T.cartan T.pos
      (fun _ => R.finrank_cartanRootSpace_eq_one T.cartan) hx, by simp⟩
  have hs := (T.orbitalRay hI l c v).supported
    ((T.orbitalRay_over hI l c v).mono (limits_eq_orbit T.connected T.cartan.1 ha).le) n
  refine ⟨⟨{(T.x.val.1 : R.zeroGroup)}, finite_singleton _, ?_⟩, hs⟩
  exact (RegularPoint.orbital R hI l).supported_mono
    (subset_iUnion₂_of_subset _ (mem_singleton _) Subset.rfl) hs

end Source
end Langlands.Endoscopy.GeometricTransfer.Cayley
