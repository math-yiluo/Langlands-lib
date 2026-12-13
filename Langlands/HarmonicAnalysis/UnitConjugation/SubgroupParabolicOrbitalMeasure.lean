import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicCommutator
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicOrbitalMeasure
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupOrbitalDistribution

/-! # The subgroup orbital measure in parabolic coordinates -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

set_option maxHeartbeats 1200000

open Function MeasureTheory QuotientIntegration Set _root_.Topology
open scoped ENNReal

universe u v

variable (F : Type u) [NontriviallyNormedField F] {A : Type v} [NormedRing A]
  [NormedAlgebra F A] [FiniteDimensional F A] {e : A}

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e
local notation "j" => Units.map (AlgHom.toMonoidHom' (Subalgebra.val Levi))

variable (he : IsIdempotentElem e) (X : Subalgebra.centralizer F ({e} : Set A))
  (hX : (X : A) ∈ regularSet F A)
  (K : OpenSubgroup Aˣ) (Γ : Subgroup Aˣ)

local notation "J" => conjugationCentralizer X
local notation "H" => conjugationCentralizer (X : A)
local notation "Q" => LeftQuotient J
local notation "QG" => LeftQuotient H

/-- The admissible Levi and compact coordinates of the subgroup orbit. -/
def parabolicLeviCompactCell : Set (Q × K) :=
  (fun p : Q × K => parabolicOrbitalQuotientPoint F he X hX K (p.1, 0, p.2)) ⁻¹'
    subgroupOrbitCell H Γ

theorem mem_parabolicLeviCompactCell_mk [Γ.Normal] (m : Leviˣ) (k : K) :
    (leftQuotientMap J m, k) ∈ parabolicLeviCompactCell F he X hX K Γ ↔
      j m * (k : Aˣ) ∈ H ⊔ Γ := by
  change parabolicOrbitalQuotientPoint F he X hX K (leftQuotientMap J m, 0, k) ∈
    subgroupOrbitCell H Γ ↔ _
  rw [parabolicOrbitalQuotientPoint_mk, show upperCornerUnit F he 0 = 1 from
    Units.ext (add_zero (1 : A)), one_mul]
  exact Set.ext_iff.mp (preimage_subgroupOrbitCell H Γ) _

theorem isClopen_parabolicLeviCompactCell [Γ.Normal] (hΓ : IsOpen (Γ : Set Aˣ)) :
    IsClopen (parabolicLeviCompactCell F he X hX K Γ) := by
  exact (isClopen_subgroupOrbitCell H Γ hΓ).preimage
    ((continuous_parabolicOrbitalQuotientPoint F he X hX K).comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))

variable [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ]
  [MeasurableSpace (LeftQuotient (conjugationCentralizer X))]
  [MeasurableSpace (LeftQuotient (conjugationCentralizer (X : A)))]
  [BorelSpace (LeftQuotient (conjugationCentralizer (X : A)))]

/-- Restricting the ambient orbital measure to a subgroup containing the
commutators restricts the parabolic measure in its Levi and compact coordinates. -/
def SubgroupParabolicOrbitalMeasureStatement [CharZero F] (νM : Measure Q) (ν : Measure Upper)
    (μK : Measure K) (νG : Measure QG) (c : ℝ≥0∞) : Prop :=
  have := ‹BorelSpace (LeftQuotient (conjugationCentralizer (X : A)))›;
  have := ‹BorelSpace A›;
  IsOpen (Γ : Set Aˣ) → commutator Aˣ ≤ Γ →
  IsClosedEmbedding (orbitalPoint (X : A)) → Measurable (parabolicOrbitalPoint F X K) →
  (νM.prod (ν.prod μK)).map (parabolicOrbitalPoint F X K) =
    c • νG.map (orbitalPoint (X : A)) →
  ((νM.prod (ν.prod μK)).restrict
      ((fun p : Q × (Upper × K) => (p.1, p.2.2)) ⁻¹'
        parabolicLeviCompactCell F he X hX K Γ)).map (parabolicOrbitalPoint F X K) =
    c • (νG.restrict (subgroupOrbitCell H Γ)).map (orbitalPoint (X : A))

theorem map_parabolicOrbitalPoint_restrict_subgroup [CharZero F]
    (νM : Measure Q) (ν : Measure Upper) (μK : Measure K) (νG : Measure QG) (c : ℝ≥0∞) :
    SubgroupParabolicOrbitalMeasureStatement F he X hX K Γ νM ν μK νG c := by
  intro hΓ hcomm hΩ hΦ hmap
  have : Γ.Normal := Subgroup.Normal.of_commutator_le Aˣ hcomm
  let C := subgroupOrbitCell H Γ
  let D := orbitalPoint (X : A) '' C
  have hD : MeasurableSet D := hΩ.measurableEmbedding.measurableSet_image'
    (isClopen_subgroupOrbitCell H Γ hΓ).2.measurableSet
  have hpre :
      parabolicOrbitalPoint F X K ⁻¹' D =
        (fun p : Q × (Upper × K) => (p.1, p.2.2)) ⁻¹'
          parabolicLeviCompactCell F he X hX K Γ := by
    refine Set.ext ?_
    rintro ⟨q, w, k⟩
    obtain ⟨m, rfl⟩ := Quotient.exists_rep q
    change parabolicOrbitalPoint F X K (leftQuotientMap J m, w, k) ∈ D ↔
      (leftQuotientMap J m, k) ∈ parabolicLeviCompactCell F he X hX K Γ
    have hreg : ((orbitalPoint X (leftQuotientMap J m) : Levi) : A) ∈ regularSet F A := by
      rw [orbitalPoint_mk]
      change (((j m)⁻¹ : Aˣ) : A) * (X : A) * (j m : Aˣ).val ∈ regularSet F A
      simpa only [inv_inv] using (conj_mem_regularSet_iff F (j m)⁻¹ (X : A)).2 hX
    obtain ⟨z, rfl⟩ := (upperCornerAdjoint_bijective_of_mem_regularSet F he _ hreg).2 w
    rw [← orbitalPoint_mul_coordinates F he X hX K (leftQuotientMap J m) (z, k),
      parabolicOrbitalQuotientPoint_mk, mem_parabolicLeviCompactCell_mk]
    change orbitalPoint (X : A)
      (leftQuotientMap H (j m * (upperCornerUnit F he z * (k : Aˣ)))) ∈
        orbitalPoint (X : A) '' C ↔ _
    rw [hΩ.injective.mem_set_image, show C = subgroupOrbitCell H Γ from rfl]
    change j m * (upperCornerUnit F he z * (k : Aˣ)) ∈
      leftQuotientMap H ⁻¹' subgroupOrbitCell H Γ ↔ _
    rw [preimage_subgroupOrbitCell H Γ]
    have hn : upperCornerUnit F he z ∈ Γ :=
      hcomm (upperCornerUnits_le_commutator F A two_ne_zero he ⟨Multiplicative.ofAdd z, rfl⟩)
    have hk : (k : Aˣ)⁻¹ * upperCornerUnit F he z * (k : Aˣ) ∈ Γ := by
      simpa only [inv_inv] using ‹Γ.Normal›.conj_mem _ hn (k : Aˣ)⁻¹
    rw [show j m * (upperCornerUnit F he z * (k : Aˣ)) =
        j m * (k : Aˣ) * ((k : Aˣ)⁻¹ * upperCornerUnit F he z * (k : Aˣ)) by
      simp [mul_assoc]]
    exact (H ⊔ Γ).mul_mem_cancel_right ((le_sup_right : Γ ≤ H ⊔ Γ) hk)
  rw [← hpre, ← Measure.restrict_map hΦ hD, hmap, Measure.restrict_smul,
    Measure.restrict_map hΩ.continuous.measurable hD,
    show orbitalPoint (X : A) ⁻¹' D = C from preimage_image_eq _ hΩ.injective]

end Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
