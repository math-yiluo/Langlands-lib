import Langlands.Covering.KazhdanPatterson.CoverIwahoriTransport
import Langlands.Covering.KazhdanPatterson.KPCartanLattice
import Langlands.Covering.KazhdanPatterson.KPCasselmanIntegralAssembly
import Langlands.Covering.KazhdanPatterson.KPSegmentCasselmanReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.IwahoriContractionUpperBound
import Langlands.Representation.Jacquet.IwahoriModulusIndex

/-! # Casselman sufficiency on the finite cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BruhatTits.SpecialCompact
open ClosedSemidirect (trivialRadicalCharacter)
open GeneralLinear (BlockShape)
open HarishChandraSchwartz
open Jacquet
open MeasureTheory
open NormalizedTwoCocycle.Extension (projection)
open scoped BigOperators

attribute [local instance] trivialCoefficientAction

universe u v

private theorem doubleCosetIndex_le_inverseHalfModulus_sq
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (T : ClosedSemidirect.Triple G) (O : Subgroup G)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (z : Subgroup.center T.M)
    (hfactor : HasIwahoriIntersectionDecomposition K.toSubgroup T.M T.U O)
    (h : IsIwahoriContraction K T.U T.M O z.val.val) :
    doubleCosetIndex K.toSubgroup z.val.val ≠ 0 ∧
      (doubleCosetIndex K.toSubgroup z.val.val : ℝ) ≤ ‖(T.inverseHalfModulus z.val : ℂ)‖ ^ 2 := by
  let g : G := z.val.val
  have hM : ambientConjugate g ((K.toSubgroup ⊓ T.M : Subgroup G) : Set G) =
      K.toSubgroup ⊓ T.M := by
    ext x
    have hcomm (y : G) (hy : y ∈ K.toSubgroup ⊓ T.M) : Commute y g :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property ⟨y, hy.2⟩)
    constructor
    · rintro ⟨y, hy, rfl⟩
      show g * y * g⁻¹ ∈ (K.toSubgroup ⊓ T.M : Subgroup G)
      rw [← (hcomm y hy).eq, mul_assoc, mul_inv_cancel, mul_one]
      exact hy
    · intro hx
      refine ⟨x, hx, ?_⟩
      show g * x * g⁻¹ = x
      rw [← (hcomm x hx).eq, mul_assoc, mul_inv_cancel, mul_one]
  have hO : ambientConjugate g⁻¹ ((K.toSubgroup ⊓ O : Subgroup G) : Set G) ⊆
      K.toSubgroup ⊓ O := by
    rintro _ ⟨y, hy, rfl⟩
    show g⁻¹ * y * g⁻¹⁻¹ ∈ (K.toSubgroup ⊓ O : Subgroup G)
    rw [inv_inv]
    exact h.lower y hy
  have hidx : conjSubgroup g (K.toSubgroup ⊓ T.U) = conjRadicalPiece K T.U g := by
    ext x
    rw [mem_conjSubgroup, mem_conjRadicalPiece]
    constructor
    · intro hx
      exact ⟨g⁻¹ * x * g, hx, by group⟩
    · rintro ⟨y, hy, rfl⟩
      convert hy using 1
      group
  have hfin := iwahoriIndex_ne_zero hK T.closed_U (T.normalizes z.val.property)
  have hbound := doubleCosetIndex_le_unipotent_contraction K.toSubgroup T.M T.U O g hfactor hM hO
    (by rw [hidx]; exact hfin)
  refine ⟨hbound.1, ?_⟩
  have hnorm : ‖(T.inverseHalfModulus z.val : ℂ)‖ ^ 2 = (iwahoriIndex K T.U z.val : ℝ) :=
    norm_closedInverseHalfCharacter_sq hK T.closed_U T.M T.normalizes z.val h.upper
  rw [hnorm]
  exact_mod_cast (show doubleCosetIndex K.toSubgroup g ≤ iwahoriIndex K T.U g by
    have h2 := hbound.2
    rw [hidx] at h2
    exact h2)

/-- Strict spectra in all maximal normalized Jacquet modules imply square
integrability of every smooth coefficient on the actual centre quotient. -/
theorem kpCasselmanSufficiency : KPCasselmanSufficiencyStatement.{u, v} := by
  intro F _ _ _ _ r n hr hn σ D ε π
  cases r with
  | zero => omega
  | succ m =>
    let : TopologicalSpace σ.Extension := D.topology
    let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    let : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
    let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    let Q := σ.Extension ⧸ Subgroup.center σ.Extension
    let : MeasurableSpace Q := borel Q
    let : BorelSpace Q := ⟨rfl⟩
    change ∀ (μ : Measure Q) [Measure.IsHaarMeasure μ],
      Nonempty (UnitaryCentralCharacter π.obj.representation) →
      HasStrictKPMaximalJacquetSpectra σ D hn ε π →
      π.obj.IsSquareIntegrableModuloCenter μ
    intro μ _ hunit hspectrum
    obtain ⟨c⟩ := hunit
    let I := Fin (m + 1 - 1)
    let B (i : I) := kpMaximalJacquetShape (m + 1) i
    let T (i : I) := kpParabolicTriple σ D hn (B i)
    let O (i : I) := kpOppositeParabolicTriple σ D hn (B i)
    let z (i : I) : Subgroup.center (T i).M :=
      ⟨kpLeviPrefixUniformizerPower σ (B i) 1, kpLeviPrefixUniformizerPower_mem_center σ (B i) 1⟩
    let q (i : I) : ℂˣ := (T i).inverseHalfModulus (z i).val
    let w (i : I) : ℝ := ‖(q i : ℂ)‖ ^ 2
    let e := kpCartanLattice σ
    let τ : Multiplicative (I → ℕ) →* σ.Extension :=
      e.comp
        { toFun := fun d => Multiplicative.ofAdd (fun i => (d.toAdd i : ℤ))
          map_one' := rfl
          map_mul' := fun a b => by
            congr }
    let lattice (d : I → ℕ) := τ (Multiplicative.ofAdd d)
    have hsingle (i : I) : e (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) = (z i).val.val := by
      simpa [e, z] using kpCartanLattice_single σ i 1
    have hτ (i : I) : lattice (Pi.single i 1) = (z i).val.val := by
      change e (Multiplicative.ofAdd (fun j => (((Pi.single i (1 : ℕ) : I → ℕ) j : ℕ) : ℤ))) = _
      rw [show (fun j => (((Pi.single i (1 : ℕ) : I → ℕ) j : ℕ) : ℤ)) = Pi.single i 1 from by
        funext j
        by_cases h : j = i
        · subst j
          simp
        · simp [Pi.single_eq_of_ne h]]
      exact hsingle i
    have hsum (d : I → ℕ) : (∑ i, d i • Pi.single i (1 : ℤ)) = fun i => (d i : ℤ) := by
      rw [show (∑ i, d i • Pi.single i (1 : ℤ)) = ∑ i, Pi.single i (d i : ℤ) from by
        apply Finset.sum_congr rfl
        intro i _
        funext j
        by_cases h : j = i
        · subst j
          simp
        · simp [Pi.single_eq_of_ne h]]
      exact Finset.univ_sum_single _
    have hcontract (L : OpenSubgroup σ.Extension)
        (hdata : ∀ B', HasKPBlockIwahoriContractions σ D hn L B') (i : I) :
        IsIwahoriContraction L (T i).U (T i).M (O i).U (z i).val.val := by
      obtain ⟨a, ha, hmono⟩ := kpLeviPrefixUniformizerPower_strictProjection σ hn i
      exact (hdata (B i)).2.2 (z i) a ha hmono
    obtain ⟨K, S, hK, hS, hcover⟩ := exists_kpCartanLattice_cover σ D hr hn
    have hw (i : I) : 0 ≤ w i := sq_nonneg _
    refine cartanLatticeSquareIntegrable_of_smooth π.obj lattice w hw K.toSubgroup S hS
      hcover c μ ?_ ?_
    · obtain ⟨L, hL, hLK, hdata⟩ :=
        exists_kpBlockIwahoriContractions σ D hn (K : Set σ.Extension) K.mem_nhds_one
      have hindex (i : I) : doubleCosetIndex L.toSubgroup (e (.ofAdd (Pi.single i 1))) ≠ 0 ∧
          (doubleCosetIndex L.toSubgroup (e (.ofAdd (Pi.single i 1))) : ℝ) ≤ w i := by
        rw [hsingle]
        exact doubleCosetIndex_le_inverseHalfModulus_sq (T i) (O i).U L hL (z i)
          (hdata (B i)).1 (hcontract L hdata i)
      obtain ⟨C, hC, hvol⟩ := latticeCentralQuotientVolume K L hK hL hLK e
        (fun i : I => Pi.single i 1) w hw hindex S hS μ
      refine ⟨C, hC.le, fun d t ht => ?_⟩
      have h := (hvol d t ht).2
      rw [hsum] at h
      exact h
    · have hbase (φ : SmoothDual π.obj.representation) (x : π.obj) :
          ∃ a : I → ℝ, (∀ i, 0 < a i ∧ a i ^ 2 * w i < 1) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ d : I → ℕ,
            ‖(φ : Module.Dual ℂ π.obj) (π.obj.representation (lattice d) x)‖ ≤ C * ∏ i, a i ^ d i := by
        obtain ⟨Lx, hx⟩ := π.obj.isSmooth x
        obtain ⟨Lφ, hφ⟩ := (show IsSmoothVector π.obj.representation.dual φ.val from φ.property)
        let W := (Lx : Set σ.Extension) ∩ (Lφ : Set σ.Extension)
        obtain ⟨L, hL, hLW, hdata⟩ :=
          exists_kpBlockIwahoriContractions σ D hn W (Filter.inter_mem Lx.mem_nhds_one Lφ.mem_nhds_one)
        have hx' : x ∈ fixedVectors π.obj.representation L.toSubgroup :=
          fixedVectors_antitone π.obj.representation (fun _ hg => (hLW hg).1) hx
        have hφ' : φ.val ∈ fixedVectors π.obj.representation.dual L.toSubgroup :=
          fixedVectors_antitone π.obj.representation.dual (fun _ hg => (hLW hg).2) hφ
        let T₀ := kpParabolicTriple σ D hn (BlockShape.singletons (m + 1))
        let O₀ := kpOppositeParabolicTriple σ D hn (BlockShape.singletons (m + 1))
        have hdata₀ := hdata (BlockShape.singletons (m + 1))
        have hfact : ∀ g ∈ L, ∃ l ∈ L.toSubgroup ⊓ O₀.U, ∃ m ∈ L.toSubgroup ⊓ T₀.M,
            ∃ u ∈ L.toSubgroup ⊓ T₀.U, g = l * m * u := by
          intro g hg
          obtain ⟨⟨l, m, u⟩, h⟩ := hdata₀.1.surjective ⟨g, hg⟩
          exact ⟨l.val, l.property, m.val, m.property, u.val, u.property,
            (congrArg Subtype.val h).symm⟩
        have hweak (d : I → ℕ) :
            IsWeakIwahoriContraction L T₀.U T₀.M O₀.U (lattice d) := by
          obtain ⟨a, b, hab, hproj, hmono⟩ := kpCartanLattice_dominant σ d
          rw [← show a.val.val = lattice d from hab]
          exact hdata₀.2.1 a b hproj hmono
        have hcompressed (i : I) : HasStrictLocalSpectrum ((q i : ℂ) •
            compressedAction π.obj.representation π.obj.isSmooth L hL (lattice (Pi.single i 1))) := by
          rw [hτ]
          apply hasStrictLocalSpectrum_smul_compressedAction π.obj.representation π.obj.isSmooth L hL
            (T i).normalizes (z i).val (hcontract L hdata i) (T i).inverseHalfModulus
          have h := hspectrum i
          change HasStrictLocalSpectrum (((trivialRadicalCharacter (T i)).localizedAction
            π.obj.representation) (z i).val) at h
          exact hasStrictLocalSpectrum_of_equiv
            (twistEquiv (T i).inverseHalfModulus (Jacquet.Localization.trivialEquiv
              π.obj.representation (T i).U (T i).M (T i).normalizes)).symm (z i).val h
        exact exists_weighted_coefficient_bound_of_compression π.obj L hL hfact τ hweak q hcompressed
          ⟨x, hx'⟩ φ.val hφ'
      intro φ x
      obtain ⟨a, ha, C, hC, hbound⟩ := compactTranslateLatticeBound.{u, v, 0}
        σ.Extension π.obj π.obj.representation π.obj.isSmooth I lattice w hbase K K S hK hK hS φ x
      exact ⟨a, fun i => ⟨(ha i).1.le, (ha i).2⟩, C, hC.le, hbound⟩

end Langlands.KazhdanPatterson
