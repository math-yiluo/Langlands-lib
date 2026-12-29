import Langlands.Endoscopy.Classical.TitsEvenFullParabolicProof
import Langlands.Endoscopy.Classical.EvenOrthogonalOpenCellProof

/-! # Topology of the standard parabolics of `O_{2m+2}`

For the full orthogonal group `ClassicalTits.Even.fullPoints m d` over a p-adic field and a
standard flag `s`, the standard parabolic subgroup `fullP s` is closed, and the Levi projection
`fullP s → fullM s` of the decomposition `fullParabolic hf F s` is continuous.
-/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Even

open EvenOrthogonal (StandardFlag)
open EvenOrthogonal.MatrixModel SelfDualBlocks GenericIntertwining
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}

/-- The standard parabolic `fullP s` of `O_{2m+2}` is closed: it is the preimage in
`fullPoints m d` of a conjugate of a closed block parabolic of `GL_{2m+2}(F)`. -/
theorem isClosed_fullP (s : StandardFlag m d) : IsClosed (fullP s : Set (fullPoints m d)) :=
  (Aubert.General.isClosed_conjugateSubgroup (basis (stableFlag s))
    ((shape (SplitBC.cutLabel .sp (cells (stableFlag s)))).isClosed_parabolic
      F.Carrier)).preimage continuous_subtype_val

/-- The Levi projection of the standard parabolic `fullParabolic hf F s` of `O_{2m+2}` is
continuous: it is the restriction of the Levi projection of the conjugated block parabolic of
`GL_{2m+2}(F)`, which is conjugation by `basis` composed with the continuous block projection. -/
theorem continuous_fullParabolic_projection (hf : FullParabolicStatement.{u})
    (s : StandardFlag m d) : Continuous (fullParabolic hf F s).split.projection := by
  let t := stableFlag s
  let b := shape (SplitBC.cutLabel .sp (cells t))
  refine CellCriteria.continuous_projection_comap
    (b.generalSemidirectDecomposition.conjugate (basis t))
    (factorClosed_conj (basis t) (fullIsFormGroup t).factorClosed_levi) ?_
  have h0 : Continuous fun g : b.parabolic F.Carrier =>
      ((b.generalSemidirectDecomposition.projection g : b.leviSubgroup F.Carrier) :
        GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier) := by
    have h : (fun g : b.parabolic F.Carrier =>
        ((b.generalSemidirectDecomposition.projection g : b.leviSubgroup F.Carrier) :
          GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier)) =
        fun g => b.leviEmbedding F.Carrier (b.leviProjection F.Carrier g) := by
      funext g
      rw [GeneralLinear.BlockShape.generalSemidirectDecomposition_projection]
      rfl
    rw [h]
    exact (b.leviEmbeddingContinuous F.Carrier).continuous.comp
      (b.leviProjectionContinuous F.Carrier).continuous
  have hq : Continuous fun x : Aubert.General.conjugateSubgroup (basis t)
      (b.parabolic F.Carrier) =>
      (⟨(basis t)⁻¹ * x * basis t, (Aubert.General.mem_conjugateSubgroup (basis t) _
        (x : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier)).mp x.2⟩ :
        b.parabolic F.Carrier) :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have hc := ((continuous_const (y := basis t)).mul (h0.comp hq)).mul
    (continuous_const (y := (basis t)⁻¹))
  convert hc using 1
  funext x
  exact conjugate_projection_val _ _ x

end Langlands.Endoscopy.ClassicalTits.Even
