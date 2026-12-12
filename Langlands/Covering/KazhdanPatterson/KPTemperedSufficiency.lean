import Langlands.Covering.KazhdanPatterson.KPMaximalRay
import Langlands.Covering.KazhdanPatterson.KPTemperedCartan
import Langlands.Representation.Exponents.NormalizedJacquetCompressionSpectrumProof
import Langlands.Representation.Exponents.CompressedLatticeCoefficientBoundProof
import Langlands.Representation.Classification.Tempered

/-! # A maximal Jacquet criterion for temperedness on a finite cover -/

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

private theorem tempered_doubleCosetIndex_le_inverseHalfModulus_sq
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

private theorem weighted_rate {q a t : ℝ} (hq : 0 < q) (ha : 0 < a)
    (hb : a < (q ^ t⁻¹)⁻¹) : a ^ 2 * (q ^ 2) ^ t⁻¹ < 1 := by
  have hp := Real.rpow_pos_of_pos hq t⁻¹
  rw [← one_div, lt_div_iff₀ hp] at hb
  rw [← Real.rpow_pow_comm hq.le, ← mul_pow]
  exact pow_lt_one₀ (mul_pos ha hp).le hb (by decide)

private theorem compression_rate {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (π : SmoothRep.{0,u,v} ℂ G)
    (T : ClosedSemidirect.Triple G) (O : Subgroup G)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (z : T.M)
    (h : IsIwahoriContraction K T.U T.M O z.val)
    (hs : HasUnitDiscSpectrum (characterTwistedAction π.representation T.U T.M T.normalizes
      T.inverseHalfModulus z)) (hq : 1 < ‖(T.inverseHalfModulus z : ℂ)‖)
    {t : ℝ} (ht : 1 < t) (b : ℂ) (x : fixedVectors π.representation K.toSubgroup)
    (hx : x ≠ 0) (he : compressedAction π.representation π.isSmooth K hK z.val x = b • x) :
    ‖b‖ < (‖(T.inverseHalfModulus z : ℂ)‖ ^ t⁻¹)⁻¹ := by
  let q : ℂ := T.inverseHalfModulus z
  have hp : 0 < ‖q‖ := zero_lt_one.trans hq
  by_cases hb : b = 0
  · rw [hb, norm_zero]
    exact inv_pos.mpr (Real.rpow_pos_of_pos hp _)
  have hv := jacquet_mk_ne_zero_of_compression_eigenvector π.representation π.isSmooth
    K hK T.U T.M O T.normalizes z.val h hb x hx he
  have hnorm := hs (q * b) _ hv (by
    change q • action π.representation T.U T.M T.normalizes z _ = _
    rw [← mk_compressedAction_of_iwahoriContraction π.representation π.isSmooth hK h
      T.normalizes x, he, SetLike.val_smul, map_smul, mul_smul])
  rw [norm_mul, mul_comm] at hnorm
  have hlt : ‖q‖ ^ t⁻¹ < ‖q‖ := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hq (inv_lt_one_of_one_lt₀ ht)
  rw [← one_div, lt_div_iff₀ (Real.rpow_pos_of_pos hp _)]
  exact (mul_lt_mul_of_pos_left hlt (norm_pos_iff.mpr hb)).trans_le hnorm

section Criterion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- Test the action of the first-block scalar uniformizer power on the
normalized Jacquet module of every proper maximal standard parabolic. -/
def HasBoundedKPMaximalJacquetSpectra (π : KPGenuineSmoothRep.{v, u} σ D.topology ε) : Prop :=
  letI : TopologicalSpace σ.Extension := D.topology
  ∀ i : Fin (r - 1),
    let B := kpMaximalJacquetShape r i
    let J := ((kpNormalizedJacquet σ D hn ε B).obj π).obj
    HasUnitDiscSpectrum (J.representation (kpLeviPrefixUniformizerPower σ B 1))

end Criterion

set_option maxHeartbeats 1800000 in
/-- The closed unit disc bound on maximal normalized Jacquet rays implies temperedness. -/
theorem tempered_of_maximal_unitDisc
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (hr : 0 < r) (hn : (n : F) ≠ 0)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (π : KPGenuineSmoothRep.{v, u} σ D.topology ε) :
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := σ.Extension ⧸ Subgroup.center σ.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [Measure.IsHaarMeasure μ],
      π.obj.IsAdmissible → Nonempty (UnitaryCentralCharacter π.obj.representation) →
      HasBoundedKPMaximalJacquetSpectra σ D hn ε π →
      IsTemperedModCenter π.obj.representation μ := by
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
      π.obj.IsAdmissible → Nonempty (UnitaryCentralCharacter π.obj.representation) →
      HasBoundedKPMaximalJacquetSpectra σ D hn ε π →
      IsTemperedModCenter π.obj.representation μ
    intro μ _ hadm hunit hspectrum
    obtain ⟨c⟩ := hunit
    refine ⟨hadm, c, ?_⟩
    intro ℓ v δ hδ
    let t := 1 + δ / 2
    have ht : 1 < t := by unfold t; linarith
    rw [show 2 + δ = 2 * t by unfold t; ring]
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
    refine cartanLatticeMemLp π.obj t (zero_lt_one.trans ht) lattice w hw K.toSubgroup S hS
      hcover c μ ?_ ?_ ℓ v
    · obtain ⟨L, hL, hLK, hdata⟩ :=
        exists_kpBlockIwahoriContractions σ D hn (K : Set σ.Extension) K.mem_nhds_one
      have hindex (i : I) : doubleCosetIndex L.toSubgroup (e (.ofAdd (Pi.single i 1))) ≠ 0 ∧
          (doubleCosetIndex L.toSubgroup (e (.ofAdd (Pi.single i 1))) : ℝ) ≤ w i := by
        rw [hsingle]
        exact tempered_doubleCosetIndex_le_inverseHalfModulus_sq (T i) (O i).U L hL (z i)
          (hdata (B i)).1 (hcontract L hdata i)
      obtain ⟨C, hC, hvol⟩ := latticeCentralQuotientVolume K L hK hL hLK e
        (fun i : I => Pi.single i 1) w hw hindex S hS μ
      refine ⟨C, hC.le, fun d t ht => ?_⟩
      have h := (hvol d t ht).2
      rw [hsum] at h
      exact h
    · have hbase (φ : SmoothDual π.obj.representation) (x : π.obj) :
          ∃ a : I → ℝ, (∀ i, 0 < a i ∧ a i ^ 2 * (w i) ^ t⁻¹ < 1) ∧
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
        let s (i : I) := (‖(q i : ℂ)‖ ^ t⁻¹)⁻¹
        have hq (i : I) : 1 < ‖(q i : ℂ)‖ := one_lt_norm_maximal_inverseHalfModulus σ D hn i
        have hs (i : I) : 0 < s i :=
          inv_pos.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans (hq i)) _)
        have hcompressed (i : I) (b : ℂ) (y : fixedVectors π.obj.representation L.toSubgroup)
            (hy : y ≠ 0) (he : compressedAction π.obj.representation π.obj.isSmooth L hL
              (lattice (Pi.single i 1)) y = b • y) : ‖b‖ < s i := by
          rw [hτ] at he
          refine compression_rate π.obj (T i) (O i).U L hL (z i).val (hcontract L hdata i)
            ?_ (hq i) ht b y hy he
          exact HasUnitDiscSpectrum.of_equiv
            (kpNormalizedJacquetCoinvariantEquiv (B i) σ D hn ε π).symm (z i).val (hspectrum i)
        obtain ⟨a, ha, C, hC, hbound⟩ := compressedLatticeCoefficientBound σ.Extension π.obj I
          π.obj.representation hadm L hL T₀.U T₀.M O₀.U hfact τ
          (fun d u hu => ((hweak d).upper u hu).1) (fun d l hl => ((hweak d).lower l hl).1)
          (fun d g hg => ((hweak d).levi g hg).1) s hs hcompressed ⟨x, hx'⟩ φ.val hφ'
        exact ⟨a, fun i => ⟨(ha i).1, weighted_rate (zero_lt_one.trans (hq i)) (ha i).1
          (ha i).2⟩, C, hC, hbound⟩
      intro φ x
      obtain ⟨a, ha, C, hC, hbound⟩ := compactTranslateLatticeBound.{u, v, 0}
        σ.Extension π.obj π.obj.representation π.obj.isSmooth I lattice (fun i => (w i) ^ t⁻¹) hbase K K S hK hK hS φ x
      exact ⟨a, fun i => ⟨(ha i).1.le, (ha i).2⟩, C, hC.le, hbound⟩

end Langlands.KazhdanPatterson
