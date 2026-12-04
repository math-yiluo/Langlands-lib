import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.TotallySplit
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! # The reduction of a finite constant field after scalar extension -/

universe u

open TensorProduct

namespace Langlands.AbelianScheme

/-- A reduced finite-dimensional algebra over an algebraically closed field is
a finite product of copies of the field. -/
theorem isFiniteSplit_of_finite_of_isAlgClosed
    (L A : Type u) [Field L] [IsAlgClosed L] [CommRing A] [Algebra L A]
    [Module.Finite L A] [IsReduced A] : Algebra.IsFiniteSplit L A := by
  let : IsArtinianRing A := isArtinian_of_tower L inferInstance
  let I := MaximalSpectrum A
  let residue (i : I) := A ⧸ i.asIdeal
  let e (i : I) : L ≃ₐ[L] residue i :=
    AlgEquiv.ofBijective (Algebra.ofId L (residue i))
      IsAlgClosed.algebraMap_bijective_of_isIntegral
  let a : A ≃ₐ[L] (∀ i : I, residue i) := (IsArtinianRing.equivPi A).restrictScalars L
  exact Algebra.IsFiniteSplit.of_algEquiv
    ((AlgEquiv.piCongrRight e).trans a.symm)

/-- Extending a finite field extension to an algebraically closed field gives a
reduced algebra exactly when the extension is separable. -/
theorem finiteExtension_tensor_isReduced_iff_isSeparable
    (k κ L : Type u) [Field k] [Field κ] [Field L] [Algebra k κ] [Algebra k L]
    [IsAlgClosed L] [Module.Finite k κ] :
    IsReduced (L ⊗[k] κ) ↔ Algebra.IsSeparable k κ := by
  constructor
  · intro h
    let : Algebra.IsFiniteSplit L (L ⊗[k] κ) :=
      isFiniteSplit_of_finite_of_isAlgClosed L (L ⊗[k] κ)
    let : Algebra.Etale k κ := Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat L
    exact (Algebra.FormallyUnramified.iff_isSeparable k κ).mp inferInstance
  · intro h
    let : Algebra.FormallyUnramified k κ := Algebra.FormallyUnramified.of_isSeparable k κ
    exact Algebra.FormallyUnramified.isReduced_of_field L (L ⊗[k] κ)

/-- The reduced scalar algebra has dimension at most the field degree, and
strictly smaller dimension when the constants are inseparable. -/
theorem finiteExtension_reducedTensor_finrank
    (k κ L : Type u) [Field k] [Field κ] [Field L] [Algebra k κ] [Algebra k L]
    [IsAlgClosed L] [Module.Finite k κ] :
    let A := L ⊗[k] κ
    Module.finrank L (A ⧸ nilradical A) ≤ Module.finrank k κ ∧
      (¬ Algebra.IsSeparable k κ →
        Module.finrank L (A ⧸ nilradical A) < Module.finrank k κ) := by
  let A := L ⊗[k] κ
  let J := (nilradical A).restrictScalars L
  change Module.finrank L (A ⧸ J) ≤ Module.finrank k κ ∧ _
  have h := J.finrank_quotient_add_finrank
  rw [Module.finrank_baseChange] at h
  refine ⟨by omega, fun hsep ↦ ?_⟩
  have hJ : J ≠ ⊥ := by
    intro he
    have hnil : nilradical A = ⊥ := by
      ext x
      change x ∈ J ↔ x ∈ (⊥ : Submodule L A)
      rw [he]
    exact hsep ((finiteExtension_tensor_isReduced_iff_isSeparable k κ L).mp
      ((nilradical_eq_bot_iff).mp hnil))
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  have hpos : 0 < Module.finrank L J :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x, hx⟩, fun hzero ↦ hn (congrArg Subtype.val hzero)⟩
  change Module.finrank L (A ⧸ J) < Module.finrank k κ
  omega

end Langlands.AbelianScheme
