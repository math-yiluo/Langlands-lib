import Langlands.Endoscopy.Weighted.SimplyConnectedOrbits
import Langlands.Endoscopy.Weighted.CentralProjection.DoubleCosetMeasure
import Langlands.Endoscopy.Weighted.UnitRestriction

/-! # Refining the centralizer integral by simply connected orbits -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MulAction CentralProjection MeasureTheory QuotientIntegration ActionOrbital

universe u v w z p l m n

namespace RefinedUnit

variable {D : Type u} {H : Type v} {R : Type w} {S : Type z} {V₀ : Type p}
  [Group D] [Group H] [Group R] [Group S] [MulAction R V₀]

/-- The representative of a covering class, viewed in the ambient centralizer. -/
def rep (r : R →* D) (π : S →* R) (X₀ : V₀) (c : SCOrbitIndex π X₀) : r.range :=
  r.rangeRestrict (scOrbitTransporter π X₀ c)

private theorem coset_iff (j : H →* D) (r : R →* D) (π : S →* R) (X₀ : V₀)
    (T : Subgroup D) (hT : T.comap r = stabilizer R X₀) (hp : π.range = j.range.comap r)
    (b : R) (c : SCOrbitIndex π X₀) :
    (∃ t : T, ∃ h : r.range.comap j, r b = t.val * (rep r π X₀ c).val * j h.val) ↔
      b⁻¹ • X₀ ∈ orbit π.range c.out.val := by
  let a := scOrbitTransporter π X₀ c
  have ha : a⁻¹ • X₀ = c.out.val := by
    unfold a
    rw [scOrbitTransporter, inv_inv]
    exact Classical.choose_spec (mem_orbit_iff.mp c.out.property)
  change (∃ t : T, ∃ h : r.range.comap j, r b = t.val * r a * j h.val) ↔ _
  rw [← ha, mem_orbit_iff]
  constructor
  · rintro ⟨t, h, he⟩
    obtain ⟨s, hs⟩ : ∃ s, r s = j h.val := h.property
    have hs' : s ∈ π.range := by rw [hp]; exact ⟨h.val, hs.symm⟩
    have ht : b * s⁻¹ * a⁻¹ ∈ T.comap r := by
      change r _ ∈ T
      rw [map_mul, map_mul, map_inv, map_inv, hs, he, mul_inv_cancel_right, mul_inv_cancel_right]
      exact t.property
    rw [hT, mem_stabilizer_iff, mul_smul, mul_smul] at ht
    exact ⟨⟨s⁻¹, π.range.inv_mem hs'⟩, (eq_inv_smul_iff.mpr ht)⟩
  · rintro ⟨s, hs⟩
    have hs' : s.val⁻¹ ∈ π.range := π.range.inv_mem s.property
    have hs'' : s.val⁻¹ ∈ j.range.comap r := (show π.range ≤ j.range.comap r from hp.le) hs'
    obtain ⟨h, hh⟩ : ∃ h, j h = r s.val⁻¹ := hs''
    have ht : b * s.val * a⁻¹ ∈ T.comap r := by
      rw [hT, mem_stabilizer_iff, mul_smul, mul_smul]
      exact eq_inv_smul_iff.mp hs
    refine ⟨⟨_, ht⟩, ⟨h, s.val⁻¹, hh.symm⟩, ?_⟩
    dsimp only
    rw [hh, map_mul, map_mul, map_inv, map_inv, inv_mul_cancel_right, mul_inv_cancel_right]

/-- The Levi double coset condition with precisely the representatives used
in the Lie orbit sum. No surjectivity onto the ambient group is needed here. -/
theorem doubleCosets (j : H →* D) (r : R →* D) (π : S →* R) (X₀ : V₀)
    (T : Subgroup D) (hT : T.comap r = stabilizer R X₀) (hp : π.range = j.range.comap r)
    (g : r.range) :
    ∃! c : SCOrbitIndex π X₀, ∃ t : T, ∃ h : r.range.comap j,
      g.val = t.val * (rep r π X₀ c).val * j h.val := by
  obtain ⟨b, hb⟩ := g.property
  rw [← hb]
  let y : orbit R X₀ := ⟨b⁻¹ • X₀, mem_orbit_iff.mpr ⟨b⁻¹, rfl⟩⟩
  let c : SCOrbitIndex π X₀ := Quotient.mk _ y
  refine ⟨c, (coset_iff j r π X₀ T hT hp b c).mpr (Quotient.exact c.out_eq.symm), ?_⟩
  intro d hd
  have h : c = (Quotient.mk _ d.out : SCOrbitIndex π X₀) :=
    Quotient.sound ((coset_iff j r π X₀ T hT hp b d).mp hd)
  exact (h.trans d.out_eq).symm

variable {V : Type l} {W : Type m} [MulAction D V] [MulAction H W]

/-- Injectivity only along the orbit is enough to identify the stabilizer
of the projected representative. -/
theorem chartStabilizer (j : H →* D) (X : V) (pr : V → W)
    (he : ∀ h x, pr (j h • x) = h • pr x) (hi : Set.InjOn pr (orbit D X))
    (a : D) (y : W) (hy : y = pr (a⁻¹ • X)) :
    IsStabilizer j (stabilizer D X) (stabilizer H y) a := by
  intro h
  rw [mem_stabilizer_iff, mem_stabilizer_iff, hy, ← he, mul_smul, mul_smul,
    ← eq_inv_smul_iff]
  exact ⟨hi (mem_orbit_iff.mpr ⟨j h * a⁻¹, mul_smul _ _ _⟩)
    (mem_orbit_iff.mpr ⟨a⁻¹, rfl⟩), congrArg pr⟩

/-- Evaluation of the restricted character times weight on one chart. -/
theorem onChart {G : Type n} [Group G] (j : H →* D) (X : V) (pr : V → W)
    (he : ∀ h x, pr (j h • x) = h • pr x) (k : Set V) (k' : Set W)
    (hk : ∀ d : D, d • X ∈ k ↔ pr (d • X) ∈ k')
    (a : D) (y : W) (hy : y = pr (a⁻¹ • X))
    (hs : IsStabilizer j (stabilizer D X) (stabilizer H y) a)
    (e : D →* G) {Z : Subgroup G} (hZ : Z = (stabilizer D X).map e)
    (ω : G →* ℂˣ) (hω : ∀ z : Z, ω z = 1)
    (v : G → ℂ) (hv : ∀ z : Z, ∀ g, v (z.val * g) = v g)
    (hωj : ∀ h, ω (e (j h)) = 1) (hva : ∀ g, v (e a * g) = v g)
    (w : LeftQuotient (stabilizer H y) → ℂ)
    (hw : ∀ h, w (Quotient.mk _ h) = v (e (j h))) (q : LeftQuotient (stabilizer H y)) :
    orbitFunction D X (unitTest k) (chart hs q) *
      restrictedWeight e hZ ω hω v hv (chart hs q) =
      (ω (e a) : ℂ) * (orbitFunction H y (unitTest k') q * w q) := by
  induction q using Quotient.inductionOn with
  | h h =>
    change unitTest k ((a * j h)⁻¹ • X) *
      ((ω (e (a * j h)) : ℂ) * v (e (a * j h))) =
      (ω (e a) : ℂ) * (unitTest k' (h⁻¹ • y) * w (Quotient.mk _ h))
    have ht : (a * j h)⁻¹ • X ∈ k ↔ h⁻¹ • y ∈ k' := by
      rw [hk, mul_inv_rev, mul_smul, ← map_inv, he, hy]
    rw [hw, map_mul, map_mul, hωj, mul_one, hva, mul_left_comm]
    by_cases hq : h⁻¹ • y ∈ k'
    · rw [unitTest, unitTest, Set.indicator_of_mem (ht.mpr hq), Set.indicator_of_mem hq]
    · rw [unitTest, unitTest, Set.indicator_of_notMem (mt ht.mp hq), Set.indicator_of_notMem hq]

end RefinedUnit

/-- The step from (3) to the sum of integrals in (4) of §4.4, before
reintroducing the discriminant and the component index. -/
def RefinedUnitStatement : Prop :=
  ∀ {D : Type u} {H : Type v} {R : Type w} {S : Type z} {V₀ : Type p}
    {V : Type l} {W : Type m} {G : Type n}
    [Group D] [Group H] [Group R] [Group S] [Group G]
    [MulAction R V₀] [MulAction D V] [MulAction H W]
    [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D] [LocallyCompactSpace D]
    [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (j : H →* D) [j.range.Normal], Continuous j →
    ∀ (r : R →* D) (π : S →* R) (X₀ : V₀) [Fintype (SCOrbitIndex π X₀)] (X : V),
    stabilizer D X ≤ r.range → (stabilizer D X).comap r = stabilizer R X₀ →
    π.range = j.range.comap r → GeneratesModuloCover j r.range →
    ∀ (pr : V → W), (∀ h x, pr (j h • x) = h • pr x) → Set.InjOn pr (orbit D X) →
    ∀ (k : Set V) (k' : Set W), (∀ d : D, d • X ∈ k ↔ pr (d • X) ∈ k') →
    ∀ (y : SCOrbitIndex π X₀ → W),
    (∀ c, y c = pr ((RefinedUnit.rep r π X₀ c).val⁻¹ • X)) →
    ∀ [MeasurableSpace (LeftQuotient (stabilizer D X))]
      [BorelSpace (LeftQuotient (stabilizer D X))]
      [∀ c, MeasurableSpace (LeftQuotient (stabilizer H (y c)))]
      [∀ c, BorelSpace (LeftQuotient (stabilizer H (y c)))]
      (ν : Measure (LeftQuotient (stabilizer D X)))
      (ν' : ∀ c, Measure (LeftQuotient (stabilizer H (y c)))),
    (∀ c, MatchedHaar j (stabilizer D X) (stabilizer H (y c))
      (RefinedUnit.rep r π X₀ c) ν (ν' c)) →
    ∀ (e : D →* G) {Z : Subgroup G} (hZ : Z = (stabilizer D X).map e)
      (ω : G →* ℂˣ) (hω : ∀ z : Z, ω z = 1)
      (v : G → ℂ) (hv : ∀ z : Z, ∀ g, v (z.val * g) = v g),
    (∀ h, ω (e (j h)) = 1) → (∀ b : R, ∀ g, v (e (r b) * g) = v g) →
    ∀ (w : ∀ c, LeftQuotient (stabilizer H (y c)) → ℂ),
    (∀ c h, w c (Quotient.mk _ h) = v (e (j h))) →
    Integrable (fun q => orbitFunction D X (unitTest k) q * restrictedWeight e hZ ω hω v hv q) ν →
    (∫ q, orbitFunction D X (unitTest k) q * restrictedWeight e hZ ω hω v hv q ∂ν) =
      ∑ c, (ω (e (r (scOrbitTransporter π X₀ c))) : ℂ) *
        ∫ q, orbitFunction H (y c) (unitTest k') q * w c q ∂ν' c

end Langlands.Endoscopy.Weighted
