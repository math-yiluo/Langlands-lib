import Langlands.Analysis.FiniteLatticeCellL2Proof
import Langlands.Covering.KazhdanPatterson.KPCasselmanCompressionBounds
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.LatticeQuotientVolumeBound
import Langlands.Representation.MatrixCoefficient.CartanLatticeL2Statement
import Langlands.Representation.MatrixCoefficient.CompactTranslateLatticeBoundProof
import Langlands.Representation.Jacquet.IwahoriContractionAdmissibility
import Langlands.Representation.Jacquet.WeakIwahoriBasis
import Langlands.Representation.MatrixCoefficient.NormRegularityProof

/-! # Square-integrability from compact compression on a Cartan lattice -/

noncomputable section

namespace Langlands

open MeasureTheory
open scoped BigOperators ENNReal

universe uG uV uI

section SquareIntegrability

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {I : Type uI} [Fintype I] (π : SmoothRep.{0, uG, uV} ℂ G)
  [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]

/-- The Cartan lattice estimate for the smooth all-coefficients predicate. -/
theorem cartanLatticeSquareIntegrable_of_smooth
    (τ : (I → ℕ) → G) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (K : Subgroup G) (T : Set G) (hT : T.Finite)
    (hcover : ∀ g : G, ∃ d : I → ℕ, ∃ k₁ ∈ K, ∃ t ∈ T, ∃ k₂ ∈ K,
      ∃ z ∈ Subgroup.center G, g = k₁ * τ d * t * k₂ * z)
    (c : UnitaryCentralCharacter π.representation)
    (μ : Measure (G ⧸ Subgroup.center G)) [Measure.IsHaarMeasure μ]
    (hvol : ∃ D : ℝ, 0 ≤ D ∧ ∀ (d : I → ℕ) (t : G), t ∈ T →
      μ ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) ''
        DoubleCoset.doubleCoset (τ d * t) K K) ≤ ENNReal.ofReal (D * ∏ i, w i ^ d i))
    (hcoeff : ∀ (φ : SmoothDual π.representation) (v : π),
      ∃ a : I → ℝ, (∀ i, 0 ≤ a i ∧ a i ^ 2 * w i < 1) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : I → ℕ) (k₁ : G), k₁ ∈ K →
          ∀ (t : G), t ∈ T → ∀ (k₂ : G), k₂ ∈ K →
            ‖(φ : Module.Dual ℂ π) (π.representation (k₁ * τ d * t * k₂) v)‖ ≤
              C * ∏ i, a i ^ d i) :
    π.IsSquareIntegrableModuloCenter μ := by
  classical
  obtain ⟨D, hD, hvol⟩ := hvol
  let qcell : (I → ℕ) → G → Set (G ⧸ Subgroup.center G) := fun d t =>
    (QuotientGroup.mk : G → G ⧸ Subgroup.center G) ''
      DoubleCoset.doubleCoset (τ d * t) K K
  let cell : (I → ℕ) → Set (G ⧸ Subgroup.center G) := fun d => ⋃ t ∈ T, qcell d t
  have hcovers : (⋃ d, cell d) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    induction q using Quotient.inductionOn with
    | h g =>
      obtain ⟨d, k₁, hk₁, t, ht, k₂, hk₂, z, hz, rfl⟩ := hcover g
      apply Set.mem_iUnion.mpr
      refine ⟨d, Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, ?_⟩⟩⟩
      refine ⟨k₁ * τ d * t * k₂, ?_, ?_⟩
      · exact DoubleCoset.mem_doubleCoset.mpr
          ⟨k₁, hk₁, k₂, hk₂, by simp only [mul_assoc]⟩
      · change (QuotientGroup.mk (k₁ * τ d * t * k₂) : G ⧸ Subgroup.center G) =
          QuotientGroup.mk (k₁ * τ d * t * k₂ * z)
        simp only [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z).mpr hz, mul_one]
  have hvols (d : I → ℕ) :
      μ (cell d) ≤ ENNReal.ofReal (((hT.toFinset.card : ℝ) * D) * ∏ i, w i ^ d i) := by
    calc
      _ ≤ ∑ t ∈ hT.toFinset, μ (qcell d t) := by
        simpa only [Set.Finite.mem_toFinset] using
          (measure_biUnion_finset_le (μ := μ) hT.toFinset (qcell d))
      _ ≤ ∑ _t ∈ hT.toFinset, ENNReal.ofReal (D * ∏ i, w i ^ d i) :=
        Finset.sum_le_sum fun t ht => hvol d t (hT.mem_toFinset.mp ht)
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        simp
  refine ⟨c, fun φ v => ?_⟩
  obtain ⟨a, ha, C, hC, hbound⟩ := hcoeff φ v
  apply finiteLatticeCellL2 (G ⧸ Subgroup.center G) I μ
    (c.coefficientNorm φ v) (c.aestronglyMeasurable_coefficientNorm φ v (π.isSmooth v) μ)
    cell hcovers C ((hT.toFinset.card : ℝ) * D) hC
    (mul_nonneg (Nat.cast_nonneg _) hD) a w
    (fun i => (ha i).1) hw (fun i => (ha i).2) 0
  · intro d q hq
    obtain ⟨t, hq⟩ := Set.mem_iUnion.mp hq
    obtain ⟨ht, g, hg, rfl⟩ := Set.mem_iUnion.mp hq
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
    rw [c.coefficientNorm_mk, norm_norm]
    simp only [pow_zero, mul_one]
    change ‖(φ : Module.Dual ℂ π) (π.representation (k₁ * (τ d * t) * k₂) v)‖ ≤
      C * ∏ i, a i ^ d i
    simpa only [mul_assoc] using hbound d k₁ hk₁ t ht k₂ hk₂
  · exact hvols

end SquareIntegrability

end Langlands

namespace Langlands.KazhdanPatterson

open Jacquet

section Coefficients

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {I : Type uI} [Fintype I] [DecidableEq I]
  (π : SmoothRep.{0, uG, uV} ℂ G)
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  {N M O : Subgroup G}
  (hfactor : ∀ k ∈ K, ∃ l ∈ K.toSubgroup ⊓ O, ∃ m ∈ K.toSubgroup ⊓ M,
    ∃ u ∈ K.toSubgroup ⊓ N, k = l * m * u)
  (τ : Multiplicative (I → ℕ) →* G)
  (hweak : ∀ d : I → ℕ, IsWeakIwahoriContraction K N M O (τ (Multiplicative.ofAdd d)))

/-- An Iwahori factorization gives a multiplicative compression of a
weakly contracting lattice. -/
def compressedNaturalLattice :
    Representation ℂ (Multiplicative (I → ℕ)) (fixedVectors π.representation K.toSubgroup) where
  toFun d := compressedAction π.representation π.isSmooth K hK (τ d)
  map_one' := by
    rw [map_one, compressedAction_one]
    rfl
  map_mul' d e := by
    rw [map_mul τ]
    exact compressedAction_mul_of_factor π.representation π.isSmooth K hK N M O hfactor
      (τ d) (τ e) (fun u hu => ((hweak d.toAdd).upper u hu).1)
      (fun l hl => ((hweak e.toAdd).lower l hl).1) (fun m hm => ((hweak e.toAdd).levi m hm).1)

include hfactor hweak in
/-- A fixed functional sees strict weighted decay of the smooth coefficient
from the normalized compressed generator spectra. -/
theorem exists_weighted_coefficient_bound_of_compression (q : I → ℂˣ)
    (hstrict : ∀ i, HasStrictLocalSpectrum ((q i : ℂ) •
      compressedAction π.representation π.isSmooth K hK (τ (Multiplicative.ofAdd (Pi.single i 1)))))
    (x : fixedVectors π.representation K.toSubgroup)
    (ℓ : Module.Dual ℂ π) (hℓ : ℓ ∈ fixedVectors π.representation.dual K.toSubgroup) :
    ∃ a : I → ℝ, (∀ i, 0 < a i ∧ a i ^ 2 * ‖(q i : ℂ)‖ ^ 2 < 1) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ d : I → ℕ,
        ‖ℓ (π.representation (τ (Multiplicative.ofAdd d)) x.val)‖ ≤ C * ∏ i, a i ^ d i := by
  let A := compressedNaturalLattice π K hK hfactor τ hweak
  let ℓK := ℓ.comp (fixedVectors π.representation K.toSubgroup).subtype
  obtain ⟨a, ha, C, hC, h⟩ := exists_weighted_latticeCoefficient_bound A q hstrict x ℓK
  refine ⟨a, ha, C, hC, fun d => ?_⟩
  rw [StrictCartanBound.dual_apply_eq_compressedAction π.representation π.isSmooth K hK ℓ hℓ]
  exact h d

end Coefficients

end Langlands.KazhdanPatterson
