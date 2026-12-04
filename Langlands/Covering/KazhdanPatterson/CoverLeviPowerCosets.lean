import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Covering.KazhdanPatterson.CoveredLeviPowerIndex
import Langlands.Covering.KazhdanPatterson.CrossBlockCommutator
import Langlands.Representation.Geometric.WeylMinimalRepresentativeProof

/-! # Diagonal representatives for determinant-power cosets -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant upperUnipotent mem_upperUnipotent_iff)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

universe u v

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] {A : Type v} [CommGroup A] {r : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) A) (e : ℕ) (B C : BlockShape r)

/-- A diagonal matrix belongs to each standard block Levi. -/
theorem diagonalUnits_mem_leviSubgroup (d : Fin r → Fˣ) :
    diagonalUnits d ∈ C.leviSubgroup F := by
  let t (i : Fin C.length) (j : Fin (C.size i)) := d (C.index i j)
  refine ⟨fun i => diagonalUnits (t i), ?_⟩
  rw [leviEmbedding_diagonalUnits]
  congr 1
  funext k
  exact congrArg d (C.indexEquiv.apply_symm_apply k)

/-- Every determinant-power coset in a covered Levi has a representative
whose projection is diagonal. It therefore also lies in any other standard
Levi. -/
theorem exists_mul_coveredLeviPowerSubgroup (x : leviPreimage B σ) :
    ∃ (y : leviPreimage B σ) (z : coveredLeviPowerSubgroup B e σ),
      y.val ∈ leviPreimage C σ ∧ x = y * z.val := by
  let d (i : Fin B.length) := determinant (coveredLeviBlockProjection B σ x i)
  let t (i : Fin B.length) : Fin (B.size i) → Fˣ :=
    Pi.mulSingle ⟨0, B.positive i⟩ (d i)
  let g : B.Levi F := fun i => diagonalUnits (t i)
  obtain ⟨y, hy⟩ := projection_surjective σ (B.leviEmbedding F g)
  let y' : leviPreimage B σ := ⟨y, ⟨g, hy.symm⟩⟩
  have hy' : coveredLeviBlockProjection B σ y' = g :=
    B.leviEmbedding_injective F ((leviEmbedding_coveredLeviBlockProjection B σ y').trans hy)
  have hd (i : Fin B.length) : determinant (g i) = d i := by
    change determinant (diagonalUnits (Pi.mulSingle ⟨0, B.positive i⟩ (d i))) = d i
    rw [determinant_diagonalUnits, diagonalDeterminant_apply, Fintype.prod_pi_mulSingle']
  have hz : y'⁻¹ * x ∈ coveredLeviPowerSubgroup B e σ := by
    change coveredLeviBlockProjection B σ (y'⁻¹ * x) ∈ (blockPowerQuotientMap (F := F) B e).ker
    rw [mem_blockPowerQuotientMap_ker_iff, map_mul, map_inv, hy']
    intro i
    rw [mem_determinantPowerSubgroup]
    refine ⟨1, ?_⟩
    change (1 : Fˣ) ^ e = determinant ((g i)⁻¹ * coveredLeviBlockProjection B σ x i)
    rw [one_pow, map_mul, map_inv, hd]
    exact (inv_mul_cancel (d i)).symm
  refine ⟨y', ⟨y'⁻¹ * x, hz⟩, ?_, by change x = y' * (y'⁻¹ * x); group⟩
  change projection σ y ∈ C.leviSubgroup F
  rw [hy, show B.leviEmbedding F g = B.leviEmbedding F (fun i => diagonalUnits (t i)) from rfl,
    leviEmbedding_diagonalUnits]
  exact diagonalUnits_mem_leviSubgroup C _

omit B C in
/-- A lifted upper unipotent element in a covered Levi has determinant
one in every block of that Levi. -/
theorem mem_coveredLeviPowerSubgroup_of_upperUnipotent
    (B : BlockShape r) (g : leviPreimage B σ)
    (hg : projection σ g.val ∈ upperUnipotent r F) :
    g ∈ coveredLeviPowerSubgroup B e σ := by
  let x := coveredLeviBlockProjection B σ g
  have hg' := (mem_upperUnipotent_iff r F (projection σ g.val)).mp hg
  have hx (i : Fin B.length) : determinant (x i) = 1 := by
    have hEntry (a b : Fin (B.size i)) :
        (x i) a b = projection σ g.val (B.index i a) (B.index i b) := by
      rw [← leviEmbedding_coveredLeviBlockProjection B σ g, B.leviEmbedding_apply_same]
    apply Units.ext
    change (↑(x i) : Matrix (Fin (B.size i)) (Fin (B.size i)) F).det = 1
    rw [Matrix.det_of_isUpperTriangular (fun a b hab => by
      rw [hEntry]
      exact hg'.1 _ _ (Geometric.index_strictMono B i hab)),
      Finset.prod_eq_one (fun a _ => (hEntry a a).trans (hg'.2 _))]
  change x ∈ (blockPowerQuotientMap (F := F) B e).ker
  rw [mem_blockPowerQuotientMap_ker_iff]
  intro i
  exact (mem_determinantPowerSubgroup e _ _).mpr ⟨1, (one_pow e).trans (hx i).symm⟩

section Relative

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ}
  (τ : CentralTwoCocycle (GeneralLinear r K) (rootsOfUnity n K))
  (D : LocalSplitData (projection τ)) (hn : (n : K) ≠ 0)
  {I J : Finset (Fin (r - 1))}

/-- In a covered refinement, the relative radical normalizer contains
representatives of all coarse determinant-power cosets. -/
theorem kpLevi_exists_normalizer_mul_power (hIJ : I ⊆ J) (x : kpStandardLevi τ J) :
    ∃ (y : Subgroup.normalizer ((kpStandardUnipotent τ D hn I).subgroupOf (kpStandardLevi τ J)))
      (z : coveredLeviPowerSubgroup (kpRootShape r J) n τ),
      x = y.val * (show kpStandardLevi τ J from z.val) := by
  obtain ⟨y, z, hy, hx⟩ := exists_mul_coveredLeviPowerSubgroup τ n
    (kpRootShape r J) (kpRootShape r I) x
  exact ⟨⟨y, (kpStandard_isSemidirectDecomposition_of_subset τ D hn hIJ).levi_le_normalizer hy⟩,
    z, hx⟩

/-- The relative split radical lies in the coarse determinant-power subgroup. -/
theorem kpLevi_relativeUnipotent_le_power :
    (kpStandardUnipotent τ D hn I).subgroupOf (kpStandardLevi τ J) ≤
      coveredLeviPowerSubgroup (kpRootShape r J) n τ := by
  intro x hx
  apply mem_coveredLeviPowerSubgroup_of_upperUnipotent τ n
  let C := kpRootShape r I
  let s := (blockUnipotentSplitting C n hn (projection τ) (projection_surjective τ)
    τ.ker_projection_le_center (τ.ker_projection_pow n (fun a => Subtype.ext a.property))).default
  change x.val ∈ s.val.range at hx
  obtain ⟨u, hu⟩ := hx
  rw [← hu, s.property]
  exact C.unipotentSubgroup_le_upperUnipotent u.property

end Relative

end Langlands.KazhdanPatterson
