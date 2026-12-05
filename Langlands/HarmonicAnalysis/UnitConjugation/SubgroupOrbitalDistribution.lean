import Langlands.HarmonicAnalysis.UnitConjugation.OrbitalDistribution
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupInvariantDistribution
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Restricting orbital distributions to a subgroup orbit

The image of an open normal subgroup `Γ` in `H \ G` is clopen. For the
centralizer `H` of `X`, its image under the orbital map is the `Γ`-orbit of `X`.
Restriction of an orbital quotient measure to this image gives an absolutely
convergent `Γ`-invariant orbital distribution whenever the original integral
converges absolutely.
-/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Langlands.QuotientIntegration MeasureTheory Set
open scoped Pointwise

universe v

section Quotient

variable {G : Type v} [Group G]

/-- The orbit of the identity coset under right multiplication by `Γ`. -/
def subgroupOrbitCell (H Γ : Subgroup G) : Set (LeftQuotient H) :=
  leftQuotientMap H '' (Γ : Set G)

theorem leftQuotientMap_mem_subgroupOrbitCell (H Γ : Subgroup G) (g : G) :
    leftQuotientMap H g ∈ subgroupOrbitCell H Γ ↔ g ∈ (H : Set G) * (Γ : Set G) := by
  constructor
  · rintro ⟨k, hk, hkg⟩
    have h : g * k⁻¹ ∈ H := QuotientGroup.rightRel_apply.mp (Quotient.exact hkg)
    exact ⟨g * k⁻¹, h, k, hk, inv_mul_cancel_right _ _⟩
  · rintro ⟨h, hh, k, hk, rfl⟩
    refine ⟨k, hk, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
    change h ∈ H at hh
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using hh

theorem preimage_subgroupOrbitCell (H Γ : Subgroup G) [Γ.Normal] :
    leftQuotientMap H ⁻¹' subgroupOrbitCell H Γ = (H ⊔ Γ : Subgroup G) := by
  ext g
  rw [mem_preimage, leftQuotientMap_mem_subgroupOrbitCell, ← Subgroup.mul_normal H Γ]

theorem subgroupOrbitCell_eq_univ (H Γ : Subgroup G) [Γ.Normal] (h : H ⊔ Γ = ⊤) :
    subgroupOrbitCell H Γ = univ := by
  refine eq_univ_of_forall fun q => ?_
  induction q using Quotient.inductionOn with
  | h g =>
    change g ∈ leftQuotientMap H ⁻¹' subgroupOrbitCell H Γ
    rw [preimage_subgroupOrbitCell, h]
    exact Subgroup.mem_top g

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem isClopen_subgroupOrbitCell (H Γ : Subgroup G) [Γ.Normal] (hΓ : IsOpen (Γ : Set G)) :
    IsClopen (subgroupOrbitCell H Γ) := by
  have h := (leftQuotient_isOpenQuotientMap H).isQuotientMap
  have hOpen : IsOpen ((H ⊔ Γ : Subgroup G) : Set G) := Subgroup.isOpen_mono le_sup_right hΓ
  refine ⟨h.isClosed_preimage.mp ?_, h.isOpen_preimage.mp ?_⟩
  · rw [preimage_subgroupOrbitCell]
    exact (H ⊔ Γ).isClosed_of_isOpen hOpen
  · rwa [preimage_subgroupOrbitCell]

theorem preimage_rightTranslate_subgroupOrbitCell (H Γ : Subgroup G) [Γ.Normal]
    {g : G} (hg : g ∈ Γ) :
    rightTranslate H g ⁻¹' subgroupOrbitCell H Γ = subgroupOrbitCell H Γ := by
  ext q
  induction q using Quotient.inductionOn with
  | h k =>
    change leftQuotientMap H (k * g) ∈ subgroupOrbitCell H Γ ↔
      leftQuotientMap H k ∈ subgroupOrbitCell H Γ
    have hmem (x : G) : leftQuotientMap H x ∈ subgroupOrbitCell H Γ ↔ x ∈ H ⊔ Γ :=
      Set.ext_iff.mp (preimage_subgroupOrbitCell H Γ) x
    rw [hmem, hmem]
    have hΓ : Γ ≤ H ⊔ Γ := le_sup_right
    exact (H ⊔ Γ).mul_mem_cancel_right (hΓ hg)

theorem measurePreserving_rightTranslate_restrict_subgroupOrbitCell
    (H Γ : Subgroup G) [Γ.Normal] (hΓ : IsOpen (Γ : Set G))
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (ν : Measure (LeftQuotient H)) {g : G} (hg : g ∈ Γ)
    (hinv : MeasurePreserving (rightTranslate H g) ν ν) :
    MeasurePreserving (rightTranslate H g) (ν.restrict (subgroupOrbitCell H Γ))
      (ν.restrict (subgroupOrbitCell H Γ)) := by
  refine ⟨hinv.measurable, ?_⟩
  have h := Measure.restrict_map (μ := ν) hinv.measurable
    (isClopen_subgroupOrbitCell H Γ hΓ).2.measurableSet
  rw [hinv.map_eq, preimage_rightTranslate_subgroupOrbitCell H Γ hg] at h
  exact h.symm

end Quotient

section OrbitalDistribution

variable {A : Type v} [Ring A] [TopologicalSpace A]

/-- The orbital distribution through `X` restricted to the orbit of the subgroup `Γ`. -/
def subgroupOrbitalDistribution (X : A) (Γ : Subgroup Aˣ)
    [MeasurableSpace (LeftQuotient (conjugationCentralizer X))]
    (ν : Measure (LeftQuotient (conjugationCentralizer X))) (hν : OrbitalIntegralConverges X ν) :
    Distribution A :=
  orbitalDistribution X (ν.restrict (subgroupOrbitCell (conjugationCentralizer X) Γ))
    (fun f => (hν f).restrict)

theorem subgroupOrbitalDistribution_apply (X : A) (Γ : Subgroup Aˣ)
    [MeasurableSpace (LeftQuotient (conjugationCentralizer X))]
    (ν : Measure (LeftQuotient (conjugationCentralizer X))) (hν : OrbitalIntegralConverges X ν)
    (f : SchwartzBruhat A) :
    subgroupOrbitalDistribution X Γ ν hν f =
      ∫ q in subgroupOrbitCell (conjugationCentralizer X) Γ, orbitalIntegrand X f q ∂ν := rfl

theorem subgroupOrbitalDistribution_mem_supportedOn [IsTopologicalRing A] (X : A) (Γ : Subgroup Aˣ)
    [MeasurableSpace (LeftQuotient (conjugationCentralizer X))]
    (ν : Measure (LeftQuotient (conjugationCentralizer X))) (hν : OrbitalIntegralConverges X ν) :
    subgroupOrbitalDistribution X Γ ν hν ∈ Distribution.supportedOn
      (closure (range fun g : Γ => conjugationHomeomorph (g : Aˣ) X)) := by
  intro f hf
  rw [subgroupOrbitalDistribution_apply]
  apply setIntegral_eq_zero_of_forall_eq_zero
  rintro q ⟨g, hg, rfl⟩
  rw [leftQuotientMap_apply, orbitalIntegrand_mk]
  apply hf
  apply subset_closure
  exact ⟨⟨g⁻¹, Γ.inv_mem hg⟩, by simp only [conjugationHomeomorph_apply, inv_inv]⟩

theorem subgroupOrbitalDistribution_isSubgroupConjugationInvariant
    [IsTopologicalRing A] (X : A) (Γ : Subgroup Aˣ) [Γ.Normal] (hΓ : IsOpen (Γ : Set Aˣ))
    [MeasurableSpace (LeftQuotient (conjugationCentralizer X))]
    [BorelSpace (LeftQuotient (conjugationCentralizer X))]
    (ν : Measure (LeftQuotient (conjugationCentralizer X))) (hν : OrbitalIntegralConverges X ν)
    (hinv : ∀ g ∈ Γ, MeasurePreserving (rightTranslate (conjugationCentralizer X) g) ν ν) :
    IsSubgroupConjugationInvariant Γ (subgroupOrbitalDistribution X Γ ν hν) := by
  rw [isSubgroupConjugationInvariant_iff]
  intro g hg f
  simp only [subgroupOrbitalDistribution_apply, orbitalIntegrand_pullback_conjugation]
  exact (measurePreserving_rightTranslate_restrict_subgroupOrbitCell _ Γ hΓ ν (Γ.inv_mem hg)
    (hinv _ (Γ.inv_mem hg))).integral_comp
    (rightTranslate (conjugationCentralizer X) g⁻¹).measurableEmbedding _

/-- A compatible full quotient measure gives a subgroup-invariant distribution supported
in the closure of the full orbit of `X`. -/
theorem subgroupOrbitalDistribution_mem_subgroupInvariantSupportedIn_of_isCompatible
    [IsTopologicalRing A] (X : A) (Γ : Subgroup Aˣ) [Γ.Normal] (hΓ : IsOpen (Γ : Set Aˣ))
    [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    [MeasurableSpace (LeftQuotient (conjugationCentralizer X))]
    [BorelSpace (LeftQuotient (conjugationCentralizer X))]
    (μG : Measure Aˣ) (μH : Measure (conjugationCentralizer X)) [μH.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (conjugationCentralizer X)))
    (hcompat : IsCompatible (conjugationCentralizer X) μG μH ν)
    (hν : OrbitalIntegralConverges X ν) :
    subgroupOrbitalDistribution X Γ ν hν ∈ subgroupInvariantSupportedIn Γ {X} :=
  ⟨subgroupOrbitalDistribution_isSubgroupConjugationInvariant X Γ hΓ ν hν
      (fun g _ => hcompat.right_invariant g),
    orbitalDistribution_mem_supportedOn X _ _⟩

theorem subgroupOrbitalDistribution_eq_orbitalDistribution (X : A) (Γ : Subgroup Aˣ)
    [Γ.Normal] (h : conjugationCentralizer X ⊔ Γ = ⊤)
    [MeasurableSpace (LeftQuotient (conjugationCentralizer X))]
    (ν : Measure (LeftQuotient (conjugationCentralizer X))) (hν : OrbitalIntegralConverges X ν) :
    subgroupOrbitalDistribution X Γ ν hν = orbitalDistribution X ν hν := by
  ext f
  rw [subgroupOrbitalDistribution_apply, subgroupOrbitCell_eq_univ _ Γ h,
    Measure.restrict_univ, orbitalDistribution_apply]

end OrbitalDistribution

end Langlands.HarmonicAnalysis.UnitConjugation
