import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentReversalBlocks

/-!
# The intertwining integral of the reversal inside segments

The standard intertwining integral of the reversal inside the segments factors through
induction in stages into the integrals of the reversals of the segments. See the paired
Markdown.
-/

open scoped Manifold ContDiff Matrix.Norms.Operator Topology NNReal

open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.Stages

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

variable {F : Type} [RCLike F] {m : ℕ}

/-! ### The coordinates of the integral -/

theorem measurePreserving_piUncurry' {I : Type*} {K : I → Type*}
    [Fintype I] [∀ i, Fintype (K i)] {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : I) (_ : K i) => X)).symm
      (Measure.pi fun i => Measure.pi fun _ : K i => μ)
      (Measure.pi fun _ : Σ i, K i => μ) := by
  let e := MeasurableEquiv.piCurry (fun (i : I) (_ : K i) => X)
  let μ₀ := Measure.pi fun i => Measure.pi fun _ : K i => μ
  refine ⟨e.symm.measurable, (Measure.pi_eq (fun s hs => ?_)).symm⟩
  change (Measure.map e.symm μ₀) (Set.univ.pi s) = _
  rw [e.symm.map_apply (μ := μ₀) (Set.univ.pi s)]
  have he : e.symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi fun j => s ⟨i, j⟩) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h i j => h ⟨i, j⟩, fun h q => h q.1 q.2⟩
  rw [he, Measure.pi_pi, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _

variable (n k : Fin m → ℕ)

/-- The inversion coordinate functions of the reversal inside segments, read separately in each
segment. -/
noncomputable def segCoordFunctions [MeasurableSpace F] :
    (InversionCoordinates (segmentShape n k) (segmentReversal k) → F) ≃ᵐ
      (∀ i, InversionCoordinates (segmentRefinement n k i) Fin.revPerm → F) :=
  (MeasurableEquiv.piCongrLeft
      (fun _ : Σ i, InversionCoordinates (segmentRefinement n k i) Fin.revPerm => F)
      (segmentInversionCoordinatesEquiv n k).symm).trans
    (MeasurableEquiv.piCurry
      (fun (i : Fin m) (_ : InversionCoordinates (segmentRefinement n k i) Fin.revPerm) => F))

omit [RCLike F] in
theorem measurePreserving_segCoordFunctions [MeasurableSpace F] (μ : Measure F) [SigmaFinite μ] :
    MeasurePreserving (segCoordFunctions (F := F) n k)
      (Measure.pi fun _ : InversionCoordinates (segmentShape n k) (segmentReversal k) => μ)
      (Measure.pi fun i =>
        Measure.pi fun _ : InversionCoordinates (segmentRefinement n k i) Fin.revPerm => μ) :=
  (measurePreserving_piUncurry' μ).symm.comp (measurePreserving_piCongrLeft
    (fun _ : Σ i, InversionCoordinates (segmentRefinement n k i) Fin.revPerm => μ)
    (segmentInversionCoordinatesEquiv n k).symm)

omit [RCLike F] in
theorem segCoordFunctions_symm_apply [MeasurableSpace F]
    (y : ∀ i, InversionCoordinates (segmentRefinement n k i) Fin.revPerm → F) (i : Fin m)
    (q : InversionCoordinates (segmentRefinement n k i) Fin.revPerm) :
    (segCoordFunctions (F := F) n k).symm y (segmentInversionCoordinatesEquiv n k ⟨i, q⟩) =
      y i q := by
  change (Equiv.piCongrLeft (fun _ => F) (segmentInversionCoordinatesEquiv n k).symm).symm
    ((Equiv.piCurry fun i (_ : InversionCoordinates (segmentRefinement n k i) Fin.revPerm) =>
      F).symm y) (segmentInversionCoordinatesEquiv n k ⟨i, q⟩) = y i q
  rw [Equiv.piCongrLeft_symm_apply, Equiv.symm_apply_apply]
  rfl

omit [RCLike F] in
theorem segCoordFunctions_apply [MeasurableSpace F]
    (x : InversionCoordinates (segmentShape n k) (segmentReversal k) → F) (i : Fin m)
    (q : InversionCoordinates (segmentRefinement n k i) Fin.revPerm) :
    segCoordFunctions (F := F) n k x i q = x (segmentInversionCoordinatesEquiv n k ⟨i, q⟩) := by
  have h := segCoordFunctions_symm_apply (F := F) n k (segCoordFunctions (F := F) n k x) i q
  rw [MeasurableEquiv.symm_apply_apply] at h
  exact h.symm

/-! ### Determinants -/

variable {n k}

theorem normalizedDeterminantAbs_eq_one_of_norm {N : ℕ} {g : Langlands.GeneralLinear N F}
    (h : ‖Matrix.det (g : Matrix (Fin N) (Fin N) F)‖ = 1) :
    normalizedDeterminantAbs F N g = 1 := by
  apply Units.ext
  apply NNReal.eq
  rw [normalizedDeterminantAbs_apply]
  simp [h]

theorem norm_det_titsLift {N : ℕ} (τ : Equiv.Perm (Fin N)) :
    ‖Matrix.det ((titsLift F τ : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F)‖ = 1 := by
  change ‖(((permutation N F τ).val : Matrix _ _ F) *
    Matrix.diagonal (fun j => (-1 : F) ^ titsExponent τ j)).det‖ = 1
  rw [Matrix.det_mul, Matrix.det_diagonal, permutation_coe, Matrix.det_permutation, norm_mul,
    norm_prod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ⁻¹) with h | h <;> simp [h]

theorem normalizedDeterminantAbs_weyl_radical {N : ℕ} (B : BlockShape N)
    (σ : Equiv.Perm (Fin B.length)) (x : InversionCoordinates B σ → F) :
    normalizedDeterminantAbs F N ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x) = 1 := by
  rw [map_mul, map_inv,
    normalizedDeterminantAbs_eq_one_of_norm (g := weylRepresentative F B σ) (norm_det_titsLift _),
    normalizedDeterminantAbs_eq_one_of_norm, inv_one, one_mul]
  change ‖Matrix.det (((permutedShape B σ).radicalMatrix F _ : Langlands.GeneralLinear N F) :
    Matrix (Fin N) (Fin N) F)‖ = 1
  rw [BlockShape.det_radicalMatrix, norm_one]

/-! ### Factorization of the integral -/

variable {π : ∀ i, Block F (n i + 1)}

open StageTensor in
/-- On the span of products of the block inductions, the integral over the coordinates of the
segments is the tensor product of the intertwining integrals of the segments. -/
theorem segIntegral_prodSpan [MeasurableSpace F] (μ : AdditiveHaarMeasure F)
    (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ)
    (A : ∀ i, InducedMap (segInner n k π i) (segU (n := n) c s i) (segInner' n k π i)
      (permutedParameter Fin.revPerm (segU (n := n) c s i)))
    (hA : ∀ i, IsIntertwiningIntegral μ Fin.revPerm (segInner n k π i) (segU (n := n) c s i)
      (A i))
    {Ψ : (segmentBlockShape n k).Levi F → ℂ}
    (hΨ : Ψ ∈ RealLeviProducts.prodSpan fun i =>
      inducedKFinite (segInner n k π i) (segU (n := n) c s i))
    (mm : (segmentBlockShape n k).Levi F) :
    Integrable (fun y : ∀ i, InversionCoordinates (segRef n k i) Fin.revPerm → F =>
        Ψ fun i => (weylRepresentative F (segRef n k i) Fin.revPerm)⁻¹ *
          inversionRadical F (segRef n k i) Fin.revPerm (y i) * mm i)
      (Measure.pi fun i =>
        Measure.pi fun _ : InversionCoordinates (segRef n k i) Fin.revPerm => μ.measure) ∧
    ∫ y, (Ψ fun i => (weylRepresentative F (segRef n k i) Fin.revPerm)⁻¹ *
          inversionRadical F (segRef n k i) Fin.revPerm (y i) * mm i)
        ∂(Measure.pi fun i =>
          Measure.pi fun _ : InversionCoordinates (segRef n k i) Fin.revPerm => μ.measure) =
      tensorMap (fun i => inducedMapExtend (A i)) Ψ mm := by
  induction hΨ using prodSpan_induction with
  | hprod v hv =>
    have hint : ∀ i, Integrable (fun yi => v i ((weylRepresentative F (segRef n k i)
        Fin.revPerm)⁻¹ * inversionRadical F (segRef n k i) Fin.revPerm yi * mm i))
        (Measure.pi fun _ : InversionCoordinates (segRef n k i) Fin.revPerm => μ.measure) :=
      fun i => (hA i ⟨v i, hv i⟩ (mm i)).1
    refine ⟨Integrable.fintype_prod_dep hint, ?_⟩
    refine (integral_fintype_prod_eq_prod (fun i yi => v i ((weylRepresentative F (segRef n k i)
      Fin.revPerm)⁻¹ * inversionRadical F (segRef n k i) Fin.revPerm yi * mm i))).trans ?_
    refine Eq.trans ?_ (congrFun (tensorMap_prod (fun i => inducedMapExtend (A i)) v) mm).symm
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(hA i ⟨v i, hv i⟩ (mm i)).2, inducedMapExtend_apply _ (hv i)]
  | hzero =>
    refine ⟨integrable_zero _ _ _, ?_⟩
    simp
  | hadd φ ψ _ _ h₁ h₂ =>
    refine ⟨h₁.1.add h₂.1, ?_⟩
    rw [map_add]
    exact (integral_add h₁.1 h₂.1).trans (congrArg₂ (· + ·) h₁.2 h₂.2)
  | hsmul a φ _ h₁ =>
    refine ⟨h₁.1.const_mul a, ?_⟩
    rw [map_smul]
    exact (integral_const_mul a _).trans (congrArg (a * ·) h₁.2)

open StageTensor in
/-- **Factorization of the intertwining integral.** For the reversal inside segments, the
standard intertwining integral of a `K`-finite induced function converges absolutely and equals
the induced map of the intertwining integrals of the segments. -/
theorem segIntegral [MeasurableSpace F] (μ : AdditiveHaarMeasure F)
    (c : Fin m → ℂ) (s : Fin (∑ i, (k i + 1)) → ℂ)
    (A : ∀ i, InducedMap (segInner n k π i) (segU (n := n) c s i) (segInner' n k π i)
      (permutedParameter Fin.revPerm (segU (n := n) c s i)))
    (hA : ∀ i, IsIntertwiningIntegral μ Fin.revPerm (segInner n k π i) (segU (n := n) c s i)
      (A i))
    {f : Langlands.GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ}
    (hf : f ∈ inducedKFinite (flattenBlocks (segRef n k) (segInner n k π)) s)
    (g : Langlands.GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F) :
    Integrable (fun x : InversionCoordinates (segmentShape n k) (segmentReversal k) → F =>
        f ((weylRepresentative F (segmentShape n k) (segmentReversal k))⁻¹ *
          inversionRadical F (segmentShape n k) (segmentReversal k) x * g))
      (Measure.pi fun _ => μ.measure) ∧
    ∫ x, f ((weylRepresentative F (segmentShape n k) (segmentReversal k))⁻¹ *
          inversionRadical F (segmentShape n k) (segmentReversal k) x * g)
        ∂(Measure.pi fun _ => μ.measure) =
      stageMap (segmentBlockShape n k) (segZ (n := n) c s)
        (tensorMap fun i => inducedMapExtend (A i)) f g := by
  let q := iwasawaParabolic (segmentBlockShape n k) g
  let κ := iwasawaCompact (segmentBlockShape n k) g
  let mq := (segmentBlockShape n k).leviProjection F q
  let Ψ := slice (segmentBlockShape n k) (segZ (n := n) c s) f κ
  have hΨ := slice_mem_prodSpan_of_flatten (D := segRef n k) (π := segInner n k π)
    (segZ (n := n) (k := k) c s) hf κ.2
  let L : (∀ i, InversionCoordinates (segmentRefinement n k i) Fin.revPerm → F) →
      (segmentBlockShape n k).Levi F := fun y i =>
    (weylRepresentative F (segmentRefinement n k i) Fin.revPerm)⁻¹ *
      inversionRadical F (segmentRefinement n k i) Fin.revPerm (y i)
  have hU : ∀ u ∈ (segmentBlockShape n k).unipotentSubgroup F, ∀ h, f (u * h) = f h :=
    fun u hu h => (hf.1.2 []).1 u (unipotentSubgroup_le_flatten _ hu) h
  have hχL : ∀ y, inducingCharacter (segmentBlockShape n k) (segZ (n := n) c s) (L y) = 1 :=
    fun y => inducingCharacter_eq_one _ _ _ fun i =>
      normalizedDeterminantAbs_weyl_radical (segmentRefinement n k i) Fin.revPerm (y i)
  have key : ∀ x, f ((weylRepresentative F (segmentShape n k) (segmentReversal k))⁻¹ *
      inversionRadical F (segmentShape n k) (segmentReversal k) x * g) =
      inducingCharacter (segmentBlockShape n k) (segZ (n := n) c s) mq *
        Ψ (L (segCoordFunctions n k x) * mq) := by
    intro x
    have hL : (weylRepresentative F (segmentShape n k) (segmentReversal k))⁻¹ *
        inversionRadical F (segmentShape n k) (segmentReversal k) x =
        (segmentBlockShape n k).leviEmbedding F (L (segCoordFunctions n k x)) := by
      rw [weylRepresentative_segmentReversal', inversionRadical_segmentReversal', ← map_inv,
        ← map_mul]
      refine congrArg _ (funext fun i => ?_)
      have hx : segCoordFunctions (F := F) n k x i =
          fun q => x (segmentInversionCoordinatesEquiv n k ⟨i, q⟩) :=
        funext (segCoordFunctions_apply n k x i)
      change _ = (weylRepresentative F (segmentRefinement n k i) Fin.revPerm)⁻¹ *
        inversionRadical F (segmentRefinement n k i) Fin.revPerm (segCoordFunctions n k x i)
      rw [hx]
      rfl
    rw [hL]
    conv_lhs => rw [iwasawa_eq (segmentBlockShape n k) g]
    have hpar : (segmentBlockShape n k).leviEmbedding F (L (segCoordFunctions n k x)) *
        (q.1 * κ.1) =
        ((segmentBlockShape n k).leviInParabolic F (L (segCoordFunctions n k x)) * q).1 * κ.1 := by
      rw [Subgroup.coe_mul, BlockShape.leviInParabolic_val, mul_assoc]
    rw [hpar, apply_parabolic_mul_of_unipotent _ (segZ (n := n) c s) hU, map_mul,
      BlockShape.leviProjection_section, inducingCharacter_mul, hχL, one_mul]
  have hfun : (fun x : InversionCoordinates (segmentShape n k) (segmentReversal k) → F =>
      f ((weylRepresentative F (segmentShape n k) (segmentReversal k))⁻¹ *
        inversionRadical F (segmentShape n k) (segmentReversal k) x * g)) =
      (fun y => inducingCharacter (segmentBlockShape n k) (segZ (n := n) c s) mq *
        Ψ (L y * mq)) ∘ segCoordFunctions n k := funext key
  have hmp := measurePreserving_segCoordFunctions (F := F) n k μ.measure
  have hint := segIntegral_prodSpan μ c s A hA hΨ mq
  rw [hfun]
  refine ⟨(hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr
    (hint.1.const_mul _), ?_⟩
  refine (hmp.integral_comp' (fun y => inducingCharacter (segmentBlockShape n k)
    (segZ (n := n) c s) mq * Ψ (L y * mq))).trans ?_
  exact (integral_const_mul _ _).trans (congrArg _ hint.2)

end Langlands.NormalizedIntertwining.Archimedean.Stages
