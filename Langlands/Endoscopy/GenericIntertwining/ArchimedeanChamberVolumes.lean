import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamberLog

/-! # Measuring both quotient maps of a split chamber chart -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.LinearLieGroup
  Langlands.HarmonicAnalysis Langlands.LocalFactor.Archimedean ArchimedeanFactors
  _root_.MeasureTheory _root_.MeasureTheory.Measure Module WeylLift
open scoped NNReal Pointwise Matrix

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {w : WeylLift P Q} {F : Type*} [RCLike F]
  {B : RootBases S} {r : ℝ≥0} {a : WeylLift S P} {b : WeylLift S Q}

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

namespace RootImages

/-- The root map after interchanging the two directions by the compact Weyl element. -/
def turn (φ : SL2.G F →* G) : SL2.G F →* G :=
  (MulAut.conj (φ sl2Weyl)).toMonoidHom.comp φ

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem turn_upper (φ : SL2.G F →* G) (x : F) : turn φ (sl2Upper x) = φ (sl2Lower (-x)) := by
  have he : sl2Weyl * sl2Upper x = sl2Lower (-x) * sl2Weyl := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sl2Upper, sl2Lower, sl2Weyl]
  change φ sl2Weyl * φ _ * (φ sl2Weyl)⁻¹ = _
  rw [← map_mul, he, map_mul, mul_inv_cancel_right]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem turn_lower (φ : SL2.G F →* G) (x : F) : turn φ (sl2Lower x) = φ (sl2Upper (-x)) := by
  have he : sl2Weyl * sl2Lower x = sl2Upper (-x) * sl2Weyl := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sl2Upper, sl2Lower, sl2Weyl]
  change φ sl2Weyl * φ _ * (φ sl2Weyl)⁻¹ = _
  rw [← map_mul, he, map_mul, mul_inv_cancel_right]

theorem turn_images {φ : SL2.G F →* G} {A D : Set G} (h : RootImages φ A D) :
    RootImages (turn φ) D A := by
  refine ⟨(conj _).comp h.embedding, ?_, ?_⟩
  · simp_rw [turn_upper]
    exact (neg_surjective.range_comp (fun x => φ (sl2Lower x))).trans h.lower
  · simp_rw [turn_lower]
    exact (neg_surjective.range_comp (fun x => φ (sl2Upper x))).trans h.upper

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem turn_weyl (φ : SL2.G F →* G) : turn φ sl2Weyl = φ sl2Weyl :=
  mul_inv_cancel_right _ _

end RootImages

variable [MeasurableSpace w.domain] [BorelSpace w.domain]

namespace UpperLog

private local instance (w : WeylLift P Q) : MeasurableSpace w.reverseSpace := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.reverseSpace := ⟨rfl⟩

variable {φ : SL2.G F →* G} {n : ℕ}

theorem map_neg [MeasurableSpace F] [BorelSpace F] (e : UpperLog w φ) (hn : finrank ℝ F = n)
    (μ : Measure F) [IsAddHaarMeasure μ]
    (hv : μ.real (parallelepiped (e.params B b hn)) = (r : ℝ) ^ n)
    (f : F → radical Q) (hf : ∀ x, (f x : G) = φ (sl2Upper (-x))) :
    μ.map (fun x => (Quotient.mk _ (f x) : w.domain)) = B.rootVolume r b w := by
  have he : (fun x => (Quotient.mk _ (f x) : w.domain)) = (w.expDomain ∘ e.linear) ∘ Neg.neg := by
    funext x
    change Quotient.mk _ (f x) = Quotient.mk _ (w.reverseExpHomeomorph (e.linear (-x))).val
    apply congrArg (Quotient.mk _)
    exact Subtype.ext ((hf x).trans (e.exp_eq _).symm)
  have hm : Measurable e.linear := e.linear.toContinuousLinearEquiv.continuous.measurable
  rw [he, ← Measure.map_map (w.expDomain.measurable.comp hm) measurable_neg,
    Measure.map_neg_eq_self, e.rootVolume B b hn μ hv]

variable {c : ℝ≥0} {hc : 0 < c} {m : ℕ+} {A : Set G}

set_option maxHeartbeats 800000 in
theorem real_map {φ : SL2.G ℝ →* G} {z : ℝˣ} {X : RealBlocks}
    (h : RootImages φ (R.expSet w.reverseSpace) A) (hk : φ sl2Weyl ∈ R.maximalCompact)
    (hb : b.rep = 1) (hv : B.VectorVolume r (w.reverseSpace.map (R.ad b.rep⁻¹))
      (R.expSet w.reverseSpace) A 1 ⟨[(m, .real z c hc X)]⟩)
    (f : ℝ → radical Q) (hf : ∀ x, (f x : G) = φ (sl2Upper (-x))) :
    (realScaledMeasure c hc).measure.map (fun x => (Quotient.mk _ (f x) : w.domain)) =
      B.rootVolume r b w := by
  obtain ⟨e⟩ := exists_of_images h
  have he := (RootBases.VectorVolume.real_iff h hk (e.basis_image B b (finrank_self ℝ) hb)).mp hv
  apply e.map_neg (finrank_self ℝ) _ _ f hf
  rw [realScaledMeasure_measure, measureReal_nnreal_smul_apply, parallelepiped_eq_sum_segment,
    Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, segment_eq_uIcc,
    Real.volume_real_interval, sub_zero, pow_one, he, NNReal.coe_one, one_mul]

private theorem area (z : Fin 2 → ℂ) :
    volume.real (parallelepiped z) = OppositeImages.unsignedArea (z 0) (z 1) := by
  rw [← Complex.orthonormalBasisOneI.addHaar_eq_volume, measureReal_def,
    Measure.addHaar_parallelepiped, ENNReal.toReal_ofReal (abs_nonneg _),
    Complex.toBasis_orthonormalBasisOneI, Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, Complex.coe_basisOneI_repr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, OppositeImages.unsignedArea]

set_option maxHeartbeats 800000 in
theorem complex_map {φ : SL2.G ℂ →* G} {z : ℂˣ} {X : ComplexBlocks}
    (h : RootImages φ (R.expSet w.reverseSpace) A) (hk : φ sl2Weyl ∈ R.maximalCompact)
    (hb : b.rep = 1) (hv : B.VectorVolume r (w.reverseSpace.map (R.ad b.rep⁻¹))
      (R.expSet w.reverseSpace) A 1 ⟨[(m, .complex z c hc X)]⟩)
    (f : ℂ → radical Q) (hf : ∀ x, (f x : G) = φ (sl2Upper (-x))) :
    (complexScaledMeasure c hc).measure.map (fun x => (Quotient.mk _ (f x) : w.domain)) =
      B.rootVolume r b w := by
  obtain ⟨e⟩ := exists_of_images h
  have he := (RootBases.VectorVolume.complex_iff h hk (e.params_injective B b Complex.finrank_real_complex)
    (e.basis_image B b Complex.finrank_real_complex hb)).mp hv
  apply e.map_neg Complex.finrank_real_complex _ _ f hf
  rw [complexScaledMeasure_measure, measureReal_nnreal_smul_apply, NNReal.coe_mul,
    NNReal.coe_ofNat, area, he, NNReal.coe_one, one_mul]

end UpperLog

/-- The length or area test in both directions of a wall, for the same spectral block. -/
structure ChamberVolumes (w : WeylLift P Q) (B : RootBases S) (r : ℝ≥0)
    (a : WeylLift S P) (b : WeylLift S Q) (L : WallSpectrum) : Prop where
  forward : B.VectorVolume r (w.reverseSpace.map (R.ad b.rep⁻¹))
    (R.expSet w.reverseSpace) (R.expSet w.inverseLift.reverseSpace) 1 L
  backward : B.VectorVolume r (w.inverseLift.reverseSpace.map (R.ad a.rep⁻¹))
    (R.expSet w.inverseLift.reverseSpace) (R.expSet w.reverseSpace) 1 L

namespace Wall.RootMap

variable {H : P.splitPart} {ι : SL2.G F →ₜ* G}

omit [MeasurableSpace w.domain] [BorelSpace w.domain] in
theorem weyl_compact (p : RootMap w H ι) : ι.toMonoidHom sl2Weyl ∈ R.maximalCompact := by
  apply p.compact
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Weyl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

variable [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]
  {c : ℝ≥0} {hc : 0 < c} {m : ℕ+}

theorem real_measured {ι : SL2.G ℝ →ₜ* G} {z : ℝˣ} {X : RealBlocks}
    (p : RootMap w H ι) (h : RootImages ι.toMonoidHom
      (R.expSet w.inverseLift.reverseSpace) (R.expSet w.reverseSpace))
    (ha : a.rep = 1) (hb : b.rep = 1) (hv : ChamberVolumes w B r a b ⟨[(m, .real z c hc X)]⟩) :
    p.Measured (realScaledMeasure c hc).measure (B.rootVolume r b w) (B.rootVolume r a w.inverseLift) := by
  constructor
  · refine UpperLog.real_map h.turn_images ?_ hb hv.forward p.lowerRoot ?_
    · rw [RootImages.turn_weyl]; exact p.weyl_compact
    · intro x
      rw [RootImages.turn_upper, neg_neg]
      rfl
  · exact UpperLog.real_map h p.weyl_compact ha hv.backward (fun x => p.upperRoot (-x)) (fun _ => rfl)

theorem complex_measured {ι : SL2.G ℂ →ₜ* G} {z : ℂˣ} {X : ComplexBlocks}
    (p : RootMap w H ι) (h : RootImages ι.toMonoidHom
      (R.expSet w.inverseLift.reverseSpace) (R.expSet w.reverseSpace))
    (ha : a.rep = 1) (hb : b.rep = 1) (hv : ChamberVolumes w B r a b ⟨[(m, .complex z c hc X)]⟩) :
    p.Measured (complexScaledMeasure c hc).measure (B.rootVolume r b w) (B.rootVolume r a w.inverseLift) := by
  constructor
  · refine UpperLog.complex_map h.turn_images ?_ hb hv.forward p.lowerRoot ?_
    · rw [RootImages.turn_weyl]; exact p.weyl_compact
    · intro x
      rw [RootImages.turn_upper, neg_neg]
      rfl
  · exact UpperLog.complex_map h p.weyl_compact ha hv.backward (fun x => p.upperRoot (-x)) (fun _ => rfl)

end Wall.RootMap
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
