import Langlands.AbelianScheme.RegularModel.CurveGenusReducedBaseChange
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! # Geometric components over separable constants -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct TopologicalSpace

namespace Langlands.AbelianScheme

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- A geometrically integral scheme over a finite separable extension has
disjoint integral components after extension of the smaller field to an
algebraically closed field. Each component is open in the scalar extension. -/
theorem exists_integral_open_partition_of_separable_constants
    (k κ L : Type u) [Field k] [Field κ] [Field L] [Algebra k κ] [Algebra k L]
    [IsAlgClosed L] [Module.Finite k κ] [Algebra.IsSeparable k κ]
    {C : Scheme.{u}} (p : C ⟶ Spec (.of κ)) [GeometricallyIntegral p] :
    let X := pullback (p ≫ Spec.algebraMap k κ) (Spec.algebraMap k L)
    ∃ (d : ℕ) (V : Fin d → X.Opens),
      (∀ i, IsIntegral (V i).toScheme) ∧
      Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧ (⨆ i, V i = ⊤) := by
  let A := L ⊗[k] κ
  let : Algebra κ A := Algebra.TensorProduct.rightAlgebra
  let : IsReduced A := (finiteExtension_tensor_isReduced_iff_isSeparable k κ L).mpr inferInstance
  let : Algebra.IsFiniteSplit L A := isFiniteSplit_of_finite_of_isAlgClosed L A
  obtain ⟨d, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun L A
  let a := Spec.algebraMap k κ
  let b := Spec.algebraMap k L
  let ρ := Spec.algebraMap κ A
  let lA := Spec.algebraMap L A
  let X := pullback (p ≫ a) b
  let α := pullback.fst (p ≫ a) b
  let β := pullback.snd (p ≫ a) b
  let T (i : ULift.{u} (Fin d)) : CommRingCat.{u} := .of L
  let S (i : ULift.{u} (Fin d)) : Scheme.{u} := Spec (T i)
  let σ : (∐ S) ≅ Spec (.of A) :=
    asIso (sigmaSpec T) ≪≫ Scheme.Spec.mapIso
      (e.toRingEquiv.trans (RingEquiv.piCongrLeft (fun _ ↦ L) Equiv.ulift.symm)).toCommRingCatIso.op
  let ε (i : ULift.{u} (Fin d)) := Sigma.ι S i ≫ σ.hom
  let W (i : ULift.{u} (Fin d)) := (ε i).opensRange
  have hWdisj : Pairwise (fun i j ↦ Disjoint (W i) (W j)) := by
    intro i j hij
    apply Opens.coe_disjoint.mp
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have hxy : Sigma.ι S i x = Sigma.ι S j y := σ.hom.isEmbedding.injective hy.symm
    exact Set.disjoint_left.mp (Opens.coe_disjoint.mpr (disjoint_opensRange_sigmaι S i j hij))
      ⟨x, rfl⟩ ⟨y, hxy.symm⟩
  have hWcover : ⨆ i, W i = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨z, rfl⟩ := σ.hom.surjective x
    obtain ⟨i, y, rfl⟩ := (sigmaOpenCover S).exists_eq z
    exact Opens.mem_iSup.mpr ⟨i, ⟨y, rfl⟩⟩
  have hT : IsPullback ρ lA a b := isPullback_spec_tensorProduct_fields k κ L
  have hX : IsPullback α β (p ≫ a) b := IsPullback.of_hasPullback (p ≫ a) b
  let v := hT.lift (α ≫ p) β (by rw [Category.assoc, hX.w])
  have hv : IsPullback α v p ρ := hX.of_bot' hT
  let V (i : ULift.{u} (Fin d)) := v ⁻¹ᵁ W i
  have hVint (i : ULift.{u} (Fin d)) : IsIntegral (V i).toScheme := by
    let eᵢ := (ε i).isoOpensRange
    have h₀ : IsPullback ((V i).ι ≫ α) (v ∣_ W i) p ((W i).ι ≫ ρ) :=
      ((isPullback_morphismRestrict v (W i)).paste_vert hv.flip).flip
    have h₁ : IsPullback ((V i).ι ≫ α) ((v ∣_ W i) ≫ eᵢ.inv) p (ε i ≫ ρ) :=
      h₀.of_iso (Iso.refl _) (Iso.refl _) eᵢ.symm (Iso.refl _)
        (by first | rfl | (simp [eᵢ] <;> rfl)) (by first | rfl | (simp [eᵢ] <;> rfl))
        (by first | rfl | (simp [eᵢ] <;> rfl)) (by first | rfl | (simp [eᵢ] <;> rfl))
    exact GeometricallyIntegral.geometrically_isIntegral (ε i ≫ ρ) _ _ h₁
  refine ⟨d, fun i ↦ V (ULift.up i), fun i ↦ hVint _, ?_,
    (Equiv.ulift.symm.iSup_comp (g := V)).trans (v.iSup_preimage_eq_top hWcover)⟩
  intro i j hij
  apply Opens.coe_disjoint.mp
  rw [Set.disjoint_left]
  intro x hx hy
  exact Set.disjoint_left.mp
    (Opens.coe_disjoint.mpr (hWdisj (fun h ↦ hij (congrArg ULift.down h))))
    (show v x ∈ (W (ULift.up i) : Set (Spec (.of A))) from hx)
    (show v x ∈ (W (ULift.up j) : Set (Spec (.of A))) from hy)

end Langlands.AbelianScheme
