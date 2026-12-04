import Langlands.AbelianScheme.RegularModel.CurveGenusReducedBaseChange
import Langlands.AbelianScheme.RegularModel.CurvePicardTorsionBoundStatement
import WeilConjectures.AlgebraicGeometry.GlobalSectionsProper

/-! # The constant-field bound for geometric genus -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.AbelianScheme

/-- If normalization decreases the first cohomology dimension of the reduced
geometric curve, then the geometric genus is bounded by the arithmetic genus.
The bound is strict when the constants are inseparable and the arithmetic genus
is positive. -/
theorem curveGeometricGenus_le_and_lt_of_reduced_baseChange_bound
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (p : C ⟶ Spec (.of k)) [IsProper p] (hdim : topologicalKrullDim C ≤ 1)
    (hν :
      let L := AlgebraicClosure k
      let b := Spec.algebraMap k L
      let Z := pullback p b
      let : Z.nilradical.subscheme.Over (Spec (.of L)) :=
        ⟨Z.nilradical.subschemeι ≫ pullback.snd p b⟩
      curveGeometricGenus p ≤ Scheme.arithmeticGenus L Z.nilradical.subscheme) :
    let : C.Over (Spec (.of k)) := ⟨p⟩
    let : IsProper (C ↘ Spec (.of k)) := inferInstanceAs (IsProper p)
    let κ := Γ(C, ⊤)
    let : Field κ := (Scheme.isField_globalSections_of_universallyClosed (k := k) (X := C)).toField
    let : Algebra k κ := p.ΓAlgebra
    curveGeometricGenus p ≤ Scheme.arithmeticGenus k C ∧
      (¬ Algebra.IsSeparable k κ → 0 < Scheme.arithmeticGenus k C →
        curveGeometricGenus p < Scheme.arithmeticGenus k C) := by
  let : C.Over (Spec (.of k)) := ⟨p⟩
  let : IsProper (C ↘ Spec (.of k)) := inferInstanceAs (IsProper p)
  let κ := Γ(C, ⊤)
  let : Field κ := (Scheme.isField_globalSections_of_universallyClosed (k := k) (X := C)).toField
  let : Algebra k κ := p.ΓAlgebra
  let : Module.Finite k κ := Scheme.finite_globalSectionsRingHom_of_isProper
  let f := C.toSpecΓ
  let : C.Over (Spec (.of κ)) := ⟨f⟩
  let : IsProper f := p.steinFactorization_affine.2.1
  have hf : f ≫ Spec.algebraMap k κ = p := Scheme.toSpecΓ_steinFactorizationBase p
  let L := AlgebraicClosure k
  let A := L ⊗[k] κ
  let B := A ⧸ nilradical A
  let b := Spec.algebraMap k L
  let Z := pullback p b
  let r := Z.nilradical.subschemeι ≫ pullback.snd p b
  let : Z.nilradical.subscheme.Over (Spec (.of L)) := ⟨r⟩
  have h₁ := arithmeticGenus_reduction_fieldExtension_le_finrank k κ L f hdim
  dsimp only at h₁
  rw [hf] at h₁
  have h₂ := arithmeticGenus_comp_spec_algebraMap k κ f
  dsimp only at h₂
  rw [hf] at h₂
  have h₃ : curveGeometricGenus p ≤ Module.finrank L B * Scheme.arithmeticGenus κ C :=
    hν.trans h₁
  obtain ⟨hle, hlt⟩ := finiteExtension_reducedTensor_finrank k κ L
  refine ⟨h₃.trans ((Nat.mul_le_mul_right _ hle).trans_eq h₂.symm), ?_⟩
  intro hsep hpos
  have hκpos : 0 < Scheme.arithmeticGenus κ C := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at h₂
    exact hpos.ne' h₂
  exact h₃.trans_lt ((Nat.mul_lt_mul_of_pos_right (hlt hsep) hκpos).trans_eq h₂.symm)

end Langlands.AbelianScheme
