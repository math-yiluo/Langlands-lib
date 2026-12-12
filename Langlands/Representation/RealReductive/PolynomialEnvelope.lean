import Langlands.Representation.RealReductive.TorusCentralizerPolynomial
import Langlands.Representation.RealReductive.CompactCartan

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open private polynomial_comp_linear inverseNumerator polynomial_inverseNumerator
  inverseNumerator_unit from Langlands.Representation.RealReductive.WeylDiscriminantPolynomial

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) (H : Subgroup G)

/-- The real polynomial closure of the image of a subgroup, in the units. -/
def polynomialHull : Subgroup Aˣ where
  carrier := {u | ∀ p ∈ polynomialFunctions A, (∀ g ∈ H, p (R.toUnits g) = 0) → p u = 0}
  one_mem' := fun p _ h => by simpa using h 1 H.one_mem
  mul_mem' := by
    intro a b ha hb p hp h
    apply ha _ (polynomial_comp_linear (LinearMap.mulRight ℝ (b : A)) hp)
    intro g hg
    apply hb _ (polynomial_comp_linear (LinearMap.mulLeft ℝ (R.toUnits g : A)) hp)
    intro x hx
    simpa using h _ (H.mul_mem hg hx)
  inv_mem' := by
    intro a ha p hp h
    obtain ⟨n, q, hq⟩ := TorusCentralizer.exists_polynomial_substitution
      leftDeterminantPolynomial inverseNumerator polynomial_inverseNumerator hp
    have he (u : Aˣ) := hq (u : A) (↑u⁻¹ : A) (inverseNumerator_unit u)
    have hz : q.val a = 0 := by
      apply ha _ q.property
      intro g hg
      rw [he, ← map_inv, h _ (H.inv_mem hg), mul_zero]
    rw [he] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (leftDeterminantPolynomial_ne_zero a))

/-- The subgroup cut out inside the group by all polynomial equations of `H`. -/
def polynomialEnvelope : Subgroup G := (R.polynomialHull H).comap R.toUnits

theorem le_polynomialEnvelope : H ≤ R.polynomialEnvelope H :=
  fun g hg _ _ h => h g hg

theorem polynomialHull_le_hull : R.polynomialHull H ≤ R.hull := by
  intro u hu
  rw [R.mem_hull]
  exact fun p hp => hu p (R.equations_le hp) fun g _ =>
    (R.mem_hull _).mp (R.toUnits_mem_hull g) p hp

variable {H} (hθ : ∀ g ∈ H, R.cartan g ∈ H)

include hθ in
theorem dagger_mem_polynomialHull (u : Aˣ) (hu : u ∈ R.polynomialHull H) :
    R.dagger.units u ∈ R.polynomialHull H := by
  intro p hp h
  apply hu _ (polynomial_comp_linear R.dagger.linear hp)
  intro g hg
  simpa only [map_inv, R.toUnits_cartan, R.cartanUnits_apply, inv_inv] using!
    h _ (H.inv_mem (hθ g hg))

include hθ in
theorem cartan_mem_polynomialEnvelope (g : G) (hg : g ∈ R.polynomialEnvelope H) :
    R.cartan g ∈ R.polynomialEnvelope H := by
  change R.toUnits _ ∈ R.polynomialHull H
  rw [R.toUnits_cartan, R.cartanUnits_apply]
  exact Subgroup.inv_mem _ (R.dagger_mem_polynomialHull hθ _ hg)

private theorem isOpen_range_subgroup {S : Subgroup G} (hS : S ≤ R.polynomialEnvelope H)
    (ho : IsOpen ((S.subgroupOf (R.polynomialEnvelope H)) : Set (R.polynomialEnvelope H))) :
    IsOpen (((R.toUnits.comp S.subtype).range.subgroupOf (R.polynomialHull H)) :
      Set (R.polynomialHull H)) := by
  let E := R.polynomialEnvelope H
  let K := R.polynomialHull H
  let f : E → K := fun g => ⟨R.toUnits g, g.2⟩
  have he : Topology.IsEmbedding f :=
    (R.isEmbedding.comp (show Topology.IsEmbedding (Subtype.val : E → G) from
      Topology.IsEmbedding.subtypeVal)).codRestrict (K : Set Aˣ) (fun g => g.2)
  have hr : Set.range f = (Subgroup.inclusion (R.polynomialHull_le_hull H)) ⁻¹'
      ((R.toUnits.range.subgroupOf R.hull) : Set R.hull) := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, hg⟩
      change R.toUnits g = x.1 at hg
      exact ⟨⟨g, show R.toUnits g ∈ K from hg.symm ▸ x.2⟩, Subtype.ext hg⟩
  have hop : Topology.IsOpenEmbedding f := ⟨he, hr.symm ▸ R.isOpen_range.preimage
    (show Continuous (Subgroup.inclusion (R.polynomialHull_le_hull H)) from
      continuous_subtype_val.subtype_mk _)⟩
  have him : f '' (S.subgroupOf E : Set E) =
      (((R.toUnits.comp S.subtype).range.subgroupOf K) : Set K) := by
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩
    · rintro ⟨g, hg⟩
      exact ⟨⟨g, hS g.2⟩, g.2, Subtype.ext hg⟩
  rw [← him]
  exact hop.isOpenMap _ ho

/-- The inherited realization on a Cartan-stable subgroup open in the polynomial
envelope of `H`. -/
def reductiveOfOpenEnvelope (H S : Subgroup G) (hH : ∀ g ∈ H, R.cartan g ∈ H)
    (hS : ∀ g ∈ S, R.cartan g ∈ S) (hle : S ≤ R.polynomialEnvelope H)
    (ho : IsOpen ((S.subgroupOf (R.polynomialEnvelope H)) : Set (R.polynomialEnvelope H))) :
    RealReductiveGroup A S where
  dagger := R.dagger
  dagger_isPositive := R.dagger_isPositive
  toUnits := R.toUnits.comp S.subtype
  isEmbedding := R.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  equations := {p | p ∈ polynomialFunctions A ∧ ∀ g ∈ H, p (R.toUnits g) = 0}
  equations_le := fun _ h => h.1
  hull := R.polynomialHull H
  mem_hull _ := ⟨fun h p hp => h p hp.1 hp.2, fun h p hp h' => h p ⟨hp, h'⟩⟩
  dagger_mem_hull := R.dagger_mem_polynomialHull hH
  range_le := by
    rintro _ ⟨s, rfl⟩
    exact hle s.2
  isOpen_range := R.isOpen_range_subgroup hle ho
  dagger_mem_range := by
    intro g
    refine ⟨⟨_, S.inv_mem (hS _ g.2)⟩, ?_⟩
    change R.toUnits (R.cartan (g : G))⁻¹ = _
    rw [map_inv, R.toUnits_cartan, R.cartanUnits_apply, inv_inv]
    rfl

/-- The polynomial envelope itself has the inherited linear structure. -/
def envelopeReductive (H : Subgroup G) (hH : ∀ g ∈ H, R.cartan g ∈ H) :
    RealReductiveGroup A (R.polynomialEnvelope H) :=
  R.reductiveOfOpenEnvelope H _ hH (R.cartan_mem_polynomialEnvelope hH) le_rfl
    (by simp)

end Langlands.RealReductive.RealReductiveGroup
