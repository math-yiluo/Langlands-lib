import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDatum
import Langlands.AllFieldBZ.Representation.Induction.SingleBlock
import Langlands.Representation.Induction.BinaryProduct
import Mathlib.RingTheory.SimpleModule.Rank

/-! The rank-zero normalized segment product. -/

noncomputable section

namespace Langlands.AllFieldBZ.Classification.SegmentProductRankZero

open Langlands.GeneralLinear
open LocalFieldPackage.TopologicalData

universe uF uV

variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData}

/-- Any rank-zero normalized block product has a scalar carrier. -/
def zeroProductLineEquiv (B : BlockShape 0)
    (A : letI := T.topology;
      ∀ i, SmoothRep.{0,uF,uV} ℂ (GeneralLinear (B.size i) F.Carrier)) :
    letI := T.topology
    (T.normalizedProductInductionFunctor B).obj A ≃ₗ[ℂ] ℂ := by
  let := T.topology
  let : Subsingleton (GeneralLinear 0 F.Carrier) := subsingleton_of_rank_eq_zero rfl
  let σ := fun i => (A i).representation
  let V := fun i => (A i : Type uV)
  let : IsEmpty (Fin B.length) :=
    ⟨fun i => Fin.elim0 (B.index i ⟨0, B.positive i⟩)⟩
  let ρ := Representation.trivial ℂ (GeneralLinear 0 F.Carrier) (PiTensorProduct ℂ V)
  have hP : B.parabolic F.Carrier = ⊤ := by
    apply top_unique
    intro g _
    rw [Subsingleton.elim g 1]
    exact (B.parabolic F.Carrier).one_mem
  let e := Induction.smoothInducedTopEquiv (B.parabolic F.Carrier) hP
    (twist (T.parabolicHalfModulus B)
      ((B.blockTensor σ).comp (B.leviProjection F.Carrier))) ρ
    (by intro g; rw [Subsingleton.elim g 1, map_one]; rfl)
    (by intro v; exact ⟨⊤, fun _ => rfl⟩)
  exact e.toLinearEquiv.trans (PiTensorProduct.isEmptyEquiv (R := ℂ) (s := V) _)

/-- The actual empty segment product has a scalar carrier. -/
def zeroDatumLineEquiv (d : SegmentProductDatum.{uV,uF} T 0) :
    letI := T.topology
    d.induced ≃ₗ[ℂ] ℂ :=
  zeroProductLineEquiv d.shape d.blocks

/-- Every irreducible representation of the trivial rank-zero group is a line. -/
theorem finrank_one_of_irreducible
    (A : letI := T.topology; SmoothRep.{0,uF,uV} ℂ (GeneralLinear 0 F.Carrier))
    (hA : letI := T.topology; A.IsIrreducible) :
    letI := T.topology; Module.finrank ℂ A = 1 := by
  let _ := T.topology
  let : IsSimpleOrder (Subrepresentation A.representation) := hA
  let : Subsingleton (GeneralLinear 0 F.Carrier) := subsingleton_of_rank_eq_zero rfl
  rw [← isSimpleModule_iff_finrank_eq_one, isSimpleModule_iff]
  let e : Subrepresentation A.representation ≃o Submodule ℂ A :=
    { toFun := Subrepresentation.toSubmodule
      invFun := fun S => ⟨S, fun g v hv => by
        rw [Subsingleton.elim g 1, map_one]
        exact hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact e.symm.isSimpleOrder

end Langlands.AllFieldBZ.Classification.SegmentProductRankZero
