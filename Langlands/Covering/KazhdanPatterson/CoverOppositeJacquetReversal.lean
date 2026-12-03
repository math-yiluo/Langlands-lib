import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Covering.KazhdanPatterson.CoveredLeviPowerIndex
import Langlands.Covering.KazhdanPatterson.OppositeCoverParabolic
import Langlands.Representation.Aubert.General.Conjugation
import Langlands.Representation.Geometric.CoarseLeviReversal

/-! # Block reversal for the normalized opposite Jacquet module of a cover -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open Aubert.General
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open OppositeCuspidalJacquetFiltration (leviReverseEquiv reverseMatrix_mul_leviEmbedding
  reverse_leviEmbedding_leviReverseEquiv)

universe u v

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (B : BlockShape r) (g : σ.Extension) (hg : projection σ g = B.reverseMatrix F)

include hg in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The lift of a reversing permutation identifies the two covered Levi preimages. -/
theorem kpReverse_conj_mem_leviPreimage_iff (x : σ.Extension) :
    x ∈ leviPreimage B σ ↔ g⁻¹ * x * g ∈ leviPreimage B.reverse σ := by
  change projection σ x ∈ B.leviSubgroup F ↔
    projection σ (g⁻¹ * x * g) ∈ B.reverse.leviSubgroup F
  rw [map_mul, map_mul, map_inv, hg]
  constructor
  · intro hx
    obtain ⟨m, hm⟩ := hx
    refine ⟨leviReverseEquiv B m, ?_⟩
    rw [reverse_leviEmbedding_leviReverseEquiv, hm]
  · intro hx
    obtain ⟨m, hm⟩ := hx
    obtain ⟨a, rfl⟩ := (leviReverseEquiv B).surjective m
    refine ⟨a, ?_⟩
    rw [← reverseMatrix_mul_leviEmbedding B a, hm]
    group

variable (D : LocalSplitData (projection σ))

/-- Pulling a covered Levi element across the block-reversing lift. -/
def kpReverseLeviEquiv :
    letI : TopologicalSpace σ.Extension := D.topology
    leviPreimage B σ ≃ₜ* leviPreimage B.reverse σ := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  exact conjugationEquiv g (kpReverse_conj_mem_leviPreimage_iff σ B g hg)

/-- In the linear block coordinates the comparison acts by reversing the labels. -/
theorem coveredLeviBlockProjection_kpReverseLeviEquiv (x : leviPreimage B σ) :
    coveredLeviBlockProjection B.reverse σ (kpReverseLeviEquiv σ B g hg D x) =
      leviReverseEquiv B (coveredLeviBlockProjection B σ x) := by
  apply B.reverse.leviEmbedding_injective F
  rw [leviEmbedding_coveredLeviBlockProjection, reverse_leviEmbedding_leviReverseEquiv,
    leviEmbedding_coveredLeviBlockProjection]
  change projection σ (g⁻¹ * x.val * g) =
    (B.reverseMatrix F)⁻¹ * projection σ x.val * B.reverseMatrix F
  rw [map_mul, map_mul, map_inv, hg]

variable (hn : (n : F) ≠ 0)

include hg in
/-- Conjugation by the reversing lift sends the split upper radical for the reversed
shape onto the split opposite radical of the original shape. -/
theorem kpReverse_conj_mem_oppositeRadical_iff (x : σ.Extension) :
    letI : TopologicalSpace σ.Extension := D.topology
    x ∈ (kpOppositeParabolicTriple σ D hn B).U ↔
      g⁻¹ * x * g ∈ (kpParabolicTriple σ D hn B.reverse).U := by
  let : TopologicalSpace σ.Extension := D.topology
  let W := B.reverseMatrix F
  let U := B.reverse.unipotentSubgroup F
  let O := B.oppositeUnipotentSubgroup F
  let φ : U →* O :=
    ((MulAut.conj W).toMonoidHom.comp U.subtype).codRestrict O
      (fun u => (B.reverseMatrix_conj_mem_oppositeUnipotentSubgroup_iff F u.val).mpr u.property)
  have hφ : Function.Surjective φ := by
    intro o
    let y := (MulAut.conj W).symm o.val
    have hy : y ∈ U := (B.reverseMatrix_conj_mem_oppositeUnipotentSubgroup_iff F y).mp
      (by change MulAut.conj W y ∈ O; rw [show MulAut.conj W y = o.val from
        (MulAut.conj W).apply_symm_apply o.val]; exact o.property)
    exact ⟨⟨y, hy⟩, Subtype.ext ((MulAut.conj W).apply_symm_apply o.val)⟩
  let hPow := σ.ker_projection_pow n (fun a => Subtype.ext a.property)
  let up := blockUnipotentSplitting B.reverse n hn (projection σ) (projection_surjective σ)
    σ.ker_projection_le_center hPow
  let low := oppositeBlockUnipotentSplitting B n hn (projection_surjective σ)
    σ.ker_projection_le_center hPow
  let s : {s : U →* σ.Extension // ∀ u, projection σ (s u) = u.val} :=
    ⟨(MulAut.conj g⁻¹).toMonoidHom.comp (low.default.val.comp φ), fun u => by
      change projection σ (g⁻¹ * low.default.val (φ u) * (g⁻¹)⁻¹) = u.val
      rw [inv_inv, map_mul, map_mul, map_inv, low.default.property, hg]
      change W⁻¹ * (W * u.val * W⁻¹) * W = u.val
      group⟩
  have hs : s = up.default := up.uniq s
  have he (u : U) : g⁻¹ * low.default.val (φ u) * g = up.default.val u := by
    have h := congrArg (fun s : {s : U →* σ.Extension // ∀ u, projection σ (s u) = u.val} =>
      s.val u) hs
    change g⁻¹ * low.default.val (φ u) * (g⁻¹)⁻¹ = _ at h
    simpa only [inv_inv] using h
  change x ∈ low.default.val.range ↔ g⁻¹ * x * g ∈ up.default.val.range
  constructor
  · rintro ⟨o, rfl⟩
    obtain ⟨u, rfl⟩ := hφ o
    exact ⟨u, (he u).symm⟩
  · rintro ⟨u, hu⟩
    refine ⟨φ u, (MulAut.conj g⁻¹).injective ?_⟩
    simpa only [MulAut.conj_apply, inv_inv, he] using hu

/-- The opposite normalized Jacquet module is the upper module for the reversed
shape, with its Levi action transported along the block-reversing lift. -/
def kpOppositeNormalizedJacquetReversalIso
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (π : KPGenuineSmoothRep.{v, u} σ D.topology ε) :
    letI : TopologicalSpace σ.Extension := D.topology
    SmoothRep.pullback (kpReverseLeviEquiv σ B g hg D)
        ((kpNormalizedJacquet σ D hn ε B.reverse).obj π).obj ≅
      ((kpOppositeNormalizedJacquet σ D hn ε B).obj π).obj := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let T := kpParabolicTriple σ D hn B.reverse
  let O := kpOppositeParabolicTriple σ D hn B
  exact jacquetConjugationIsoApp T.isSemidirectDecomposition O.isSemidirectDecomposition g
    (kpReverse_conj_mem_leviPreimage_iff σ B g hg)
    (kpReverse_conj_mem_oppositeRadical_iff σ B g hg D hn) T.closed_U O.closed_U π.obj

end Langlands.KazhdanPatterson
