import Langlands.Covering.KazhdanPatterson.KPEllipticWindowWeyl
import Langlands.Covering.KazhdanPatterson.KPEllipticOrthogonalityReduction
import Langlands.BaseChange.EllipticLocusClopen

/-! # The elliptic character cutoff and orbital averages -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection projection_surjective)
open scoped Classical

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] {n r : ℕ}
  (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- Extend values on the regular elliptic locus by zero. -/
def kpEllipticCharacterCutoff (Θ : G.Extension → ℂ) : G.Extension → ℂ :=
  {g | IsRegularElliptic (projection G g)}.indicator Θ

theorem kpEllipticCharacterCutoff_zero (Θ : G.Extension → ℂ) (g : G.Extension)
    (hg : ¬IsRegularElliptic (projection G g)) : kpEllipticCharacterCutoff G Θ g = 0 :=
  by simp only [kpEllipticCharacterCutoff, Set.indicator, Set.mem_ofPred_eq, ite_eq_right hg]

variable [TopologicalSpace G.Extension] [IsTopologicalGroup G.Extension]
  [T2Space G.Extension] [LocallyCompactSpace G.Extension] [TotallyDisconnectedSpace G.Extension]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G.Extension V} {π : Representation ℂ G.Extension W}
  {hρ : IsAdmissible ρ} {hπ : IsAdmissible π}

theorem kpEllipticCharacterCutoff_genuine (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (hgen : ∀ a v, ρ (inl G a) v = (ε.val a : ℂ) • v) (Θ : G.Extension → ℂ)
    (hΘ : ∀ g, IsRegularElliptic (projection G g) → HasCharacterValue ρ hρ g (Θ g))
    (a : rootsOfUnity n F) (g : G.Extension) :
    kpEllipticCharacterCutoff G Θ (inl G a * g) = (ε.val a : ℂ) * kpEllipticCharacterCutoff G Θ g := by
  have he : IsRegularElliptic (projection G (inl G a * g)) ↔ IsRegularElliptic (projection G g) := by
    simp
  by_cases hg : IsRegularElliptic (projection G g)
  · unfold kpEllipticCharacterCutoff
    simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_left (he.mpr hg), ite_eq_left hg]
    exact (hΘ _ (he.mpr hg)).unique (hasCharacterValue_mul_left_of_scalar (hΘ _ hg) (hgen a))
  · rw [kpEllipticCharacterCutoff_zero G Θ _ (he.not.mpr hg),
      kpEllipticCharacterCutoff_zero G Θ _ hg, mul_zero]

theorem kpEllipticCharacterCutoff_conj (Θ : G.Extension → ℂ)
    (hΘ : ∀ g, IsRegularElliptic (projection G g) → HasCharacterValue ρ hρ g (Θ g))
    (x g : G.Extension) :
    kpEllipticCharacterCutoff G Θ (x⁻¹ * g * x) = kpEllipticCharacterCutoff G Θ g := by
  have he : IsRegularElliptic (projection G (x⁻¹ * g * x)) ↔ IsRegularElliptic (projection G g) := by
    rw [map_mul, map_mul, map_inv, BaseChange.isRegularElliptic_conj_iff]
  by_cases hg : IsRegularElliptic (projection G g)
  · unfold kpEllipticCharacterCutoff
    simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_left (he.mpr hg), ite_eq_left hg]
    exact (hΘ _ (he.mpr hg)).unique ((hΘ _ hg).conjugate x)
  · rw [kpEllipticCharacterCutoff_zero G Θ _ (he.not.mpr hg), kpEllipticCharacterCutoff_zero G Θ _ hg]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]

/-- An orbital identity on the good regular elliptic locus identifies the torus integrand. -/
theorem ellipticTorusCharacterProduct_eq_kpEllipticTorusAverage
    (hr : 0 < r) (T : WeylTorus F r)
    (hT : ∃ g, IsRegularElliptic g ∧ glCentralizer g = T.val)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (hgen : ∀ a v, ρ (inl G a) v = (ε.val a : ℂ) • v)
    (cρ : UnitaryCentralCharacter ρ) (cπ : UnitaryCentralCharacter π)
    (hc : cρ.character = cπ.character) (Θρ Θπ : G.Extension → ℂ)
    (hΘρ : ∀ t, IsRegularElliptic (projection G t) → HasCharacterValue ρ hρ t (Θρ t))
    (hΘπ : ∀ t, IsRegularElliptic (projection G t) → HasCharacterValue π hπ t (Θπ t))
    [MeasurableSpace (G.Extension ⧸ Subgroup.center G.Extension)]
    (μQ : Measure (G.Extension ⧸ Subgroup.center G.Extension)) (f : G.Extension → ℂ)
    (horb : ∀ g, IsRegularElliptic (projection G g) → IsGoodCoverElement (projection G) g →
      (∫ q, f (centralConj g q) ∂μQ) = star (Θπ g)) (t : T.val.comap (projection G)) :
    ellipticTorusCharacterProduct (projection G) (projection_surjective G)
      T cρ cπ hc Θρ Θπ hΘρ hΘπ (QuotientGroup.mk t) =
      kpEllipticTorusAverage G μQ (kpEllipticCharacterCutoff G Θρ) f T t := by
  rw [ellipticTorusCharacterProduct_mk_good_regular hr T hT ε hgen]
  unfold kpEllipticTorusAverage
  by_cases ht : IsRegularSemisimple (projection G t.val) ∧ IsGoodCoverElement (projection G) t.val
  · obtain ⟨g, hg, hC⟩ := hT
    have he := isRegularElliptic_of_regular_mem_centralizer hr hg ht.1 (by rw [hC]; exact t.property)
    rw [ite_eq_left ht, ite_eq_left ht, horb _ he ht.2]
    unfold kpEllipticCharacterCutoff
    simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_left he]
  · rw [ite_eq_right ht, ite_eq_right ht]

end Langlands.KazhdanPatterson
