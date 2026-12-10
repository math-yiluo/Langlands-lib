import Langlands.Group.GL.SingletonBlocks
import Langlands.Representation.Jacquet.DiagonalIwahoriContraction
import Langlands.Representation.Jacquet.CompressionLocalization
import Langlands.Representation.Jacquet.CompressionStableImageLocalizationProof
import Langlands.Representation.Jacquet.CompressionStabilizationProof

/-! # The stable image of principal-level Borel compression -/

noncomputable section

namespace Langlands.Jacquet

open Langlands.GeneralLinear Langlands.Conductor
open Renard.EndomorphismLocalization

universe u v

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {m : ℕ}

private theorem singleton_coordinateBlock (i : Fin (m + 1)) :
    (BlockShape.singletons (m + 1)).coordinateBlock i = i := by
  have hi : (BlockShape.singletons (m + 1)).index i (0 : Fin 1) = i :=
    BlockShape.singletons_index i (0 : Fin 1)
  have h := (BlockShape.singletons (m + 1)).coordinateBlock_index_eq i (0 : Fin 1)
  rwa [hi] at h

/-- A diagonal with strictly increasing valuations contracts the upper Borel
relative to every positive principal level. -/
theorem principalLevelBorelContraction (d : Fin (m + 1) → Eˣ)
    (hd : StrictMono fun i => ValuativeRel.valuation E (d i : E)) {a : ℕ} (ha : 0 < a) :
    let B := BlockShape.singletons (m + 1)
    IsIwahoriContraction (principalLevelOpenSubgroup E m a) (B.unipotentSubgroup E)
      (B.leviSubgroup E) (B.oppositeUnipotentSubgroup E) (Iwasawa.diagonalUnits d) := by
  dsimp only
  apply diagonalIwahoriContraction (BlockShape.singletons (m + 1)) d _ _ a ha
  · simpa only [singleton_coordinateBlock] using
      (fun i j (h : i = j) => congrArg (fun r => ValuativeRel.valuation E (d r : E)) h)
  · intro i j h
    exact hd (by simpa only [singleton_coordinateBlock] using h)

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
private theorem singleton_diag_commutes (d : Fin (m + 1) → Eˣ)
    (t : GL (Fin (m + 1)) E) (ht : t ∈ (BlockShape.singletons (m + 1)).leviSubgroup E) :
    t * Iwasawa.diagonalUnits d = Iwasawa.diagonalUnits d * t := by
  have ht' : t.val = Matrix.diagonal (fun i => t.val i i) := by
    ext i j
    by_cases h : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ h]
      apply (BlockShape.singletons (m + 1)).apply_eq_zero_of_mem_leviSubgroup ht
      simpa only [singleton_coordinateBlock] using h
  apply Units.ext
  change t.val * (Iwasawa.diagonalUnits d).val = (Iwasawa.diagonalUnits d).val * t.val
  rw [ht', Iwasawa.diagonalUnits_val, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

/-- The actual Borel quotient is bijective from the stable image of a strictly ordered
principal-level compression onto the fixed vectors for the principal-level diagonal subgroup. -/
theorem principalLevelBorelStableImage (d : Fin (m + 1) → Eˣ)
    (hd : ∀ i j : Fin (m + 1), i < j →
      ValuativeRel.valuation E (d i : E) < ValuativeRel.valuation E (d j : E))
    {a : ℕ} (ha : 0 < a) {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin (m + 1)) E) V) (hρ : IsSmooth ρ)
    (hfin : FiniteDimensional ℂ (fixedVectors ρ (principalLevelOpenSubgroup E m a).toSubgroup)) :
    let B := BlockShape.singletons (m + 1)
    Function.Bijective (stableImageJacquetMap ρ hρ (principalLevelOpenSubgroup E m a)
      (isCompact_principalLevelOpenSubgroup E m a) (Iwasawa.diagonalUnits d)
      (B.unipotentSubgroup E) (B.leviSubgroup E) (B.leviSubgroup_le_normalizer_unipotentSubgroup E)) := by
  dsimp only
  let B := BlockShape.singletons (m + 1)
  let K := principalLevelOpenSubgroup E m a
  let hK := isCompact_principalLevelOpenSubgroup E m a
  let g := Iwasawa.diagonalUnits d
  let hMN := B.leviSubgroup_le_normalizer_unipotentSubgroup E
  have hcontract := principalLevelBorelContraction d hd ha
  let q := compressionJacquetLocalizationEquiv ρ hρ hK hcontract hMN (singleton_diag_commutes d)
  obtain ⟨b, hb⟩ := compactCompression_eventuallyStable ρ hρ K hK g hfin
  have hstationary : CompactCompressionStationaryFrom ρ hρ K hK g b :=
    ⟨hb, powerKernelSup_isCompl_stableImage ρ hρ K hK g hfin⟩
  obtain ⟨e, ⟨-, hproj⟩, -⟩ := compressionStableImageLocalization ρ hρ K hK g b hstationary
  have heq : ∀ x, stableImageJacquetMap ρ hρ K hK g (B.unipotentSubgroup E)
      (B.leviSubgroup E) hMN x = q (e.symm x) := by
    intro x
    have hx := LinearMap.congr_fun hproj x.val
    change e (iota (compressedAction ρ hρ K hK g) x.val) = _ at hx
    rw [Submodule.projectionOnto_apply_left] at hx
    have hx' : e.symm x = iota (compressedAction ρ hρ K hK g) x.val := by
      simpa only [e.symm_apply_apply] using congrArg e.symm hx.symm
    rw [hx']
    exact (compressionJacquetLocalizationEquiv_iota ρ hρ hK hcontract hMN
      (singleton_diag_commutes d) x.val).symm
  rw [funext heq]
  exact q.bijective.comp e.symm.bijective

end Langlands.Jacquet
