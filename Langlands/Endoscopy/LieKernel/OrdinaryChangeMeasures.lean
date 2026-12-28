import Langlands.Endoscopy.LieKernel.ChangeReduction
import Langlands.Endoscopy.LieKernel.OrbitMeasuresProof
import Langlands.Endoscopy.LieKernel.WeylDensity

/-! # Normalizations on compatible Cartans and the normalized kernel change -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G S : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom]
  {ψ ψ' : UnitaryAdditiveCharacter F} {P : Kernel G ψ} {P' : Kernel G ψ'} {R : Kernel S ψ}
  {x : Space G} {z : Space S}

omit [CharZero F] in
theorem Kernel.Normalization.scaled_haar (N : P.Normalization) (hP : P.IsKernel)
    (hx : Regular G x) : (ENNReal.ofReal (N.b x) • P.dZ x).IsAddHaarMeasure := by
  have := hP.haar x hx
  have := ChangeMeasures.isModuleTopology_cartan (G := G) x
  have := IsModuleTopology.isTopologicalAddGroup F (Cartan G x)
  exact Measure.IsAddHaarMeasure.nnreal_smul _ (Real.toNNReal_pos.mpr (N.toralPositive x hx)).ne'

set_option maxHeartbeats 800000 in
/-- Compatible Cartans have equal measure constants for any two normalizations. -/
theorem CompatibleAt.b_eq (hP : P.IsKernel) (hR : R.IsKernel)
    (N : P.Normalization) (M : R.Normalization) {e : Cartan G x ≃ₗ[F] Cartan S z}
    (h : CompatibleAt P R x z e) : N.b x = M.b z := by
  have := ChangeMeasures.isModuleTopology_cartan (G := G) x
  have := ChangeMeasures.isModuleTopology_cartan (G := S) z
  have := IsModuleTopology.isTopologicalAddGroup F (Cartan S z)
  obtain ⟨he, hx, hz, dV, hV, hX, hZ⟩ := h
  have hdV : dV = ENNReal.ofReal (N.b x) • P.dZ x :=
    ((cartanExponentialExists G x hx).1 _ (P.measures x hx).haar).unique
      ⟨hV, hX⟩ ⟨N.scaled_haar hP hx, N.toral x hx⟩
  have hmap : (P.dZ x).map e = R.dZ z := by
    rw [ChangeMeasures.dZ_eq, ChangeMeasures.dZ_eq]
    exact map_selfDualMeasure_pairing_of_modulus_eq_one ψ _ _
      (ChangeMeasures.cartanForm_isSymm P x) (ChangeMeasures.cartanForm_isSymm R z)
      (OrbitMeasuresProof.restrict_nondegenerate P.pairing hx)
      (OrbitMeasuresProof.restrict_nondegenerate R.pairing hz) e (LinearEquiv.refl F _) he
      (by rw [LinearEquiv.det_refl, map_one])
  have hemeas : Measurable e := (IsModuleTopology.continuous_of_linearMap e.toLinearMap).measurable
  rw [hdV, Measure.map_smul _ hemeas.aemeasurable, hmap] at hZ
  obtain ⟨U, hU, h0U, -, hu⟩ := hZ
  obtain ⟨W, hW, h0W, -, hw⟩ := M.toral z hz
  exact WeylDensity.eq_of_exponential
    (fun L => selfDualMeasure fun v w : L => ψ.complex (R.pairing.form v.val w.val))
    (S₁ := Cartan S z) (T₁ := torus S z) rfl rfl (R.measures z hz).closed.measurableSet
    (hR.haar z hz) (N.toralPositive x hx) (M.toralPositive z hz)
    (μ₁ := (R.measures z hz).dh) rfl ⟨U, hU, h0U, hu⟩ ⟨W, hW, h0W, hw⟩

/-- A scaling of the Cartan self-dual measure determines the scaling of the torus measure. -/
theorem torus_measure_change (hP' : P'.IsKernel) (N : P.Normalization) (N' : P'.Normalization)
    (hx : Regular G x) {r : ℝ} (hr : 0 < r) (hd : P'.dZ x = ENNReal.ofReal r • P.dZ x) :
    (P'.measures x hx).dh = ENNReal.ofReal (N'.b x * r / N.b x) • (P.measures x hx).dh := by
  have hb := N.toralPositive x hx
  have hb' := N'.toralPositive x hx
  have hc := div_pos (mul_pos hb' hr) hb
  have := (P.measures x hx).haar
  apply ((cartanExponentialExists G x hx).2.1 _ (N'.scaled_haar hP' hx)).unique
    ⟨(P'.measures x hx).haar, N'.toral x hx⟩
  refine ⟨Measure.IsHaarMeasure.nnreal_smul _ (Real.toNNReal_pos.mpr hc).ne',
    ChangeReduction.cartanExponential_smul _ (N.toral x hx) ?_ rfl⟩
  rw [hd, smul_smul, smul_smul, ← ENNReal.ofReal_mul hb'.le, ← ENNReal.ofReal_mul hc.le,
    div_mul_cancel₀ _ hb.ne']

/-- The toral normalization ratio between two choices of Fourier data. -/
def Kernel.Normalization.ratio (N : P.Normalization) (N' : P'.Normalization) (x : Space G) : ℝ :=
  N'.b x / N.b x

omit [CharZero F] in
theorem Kernel.Normalization.ratio_pos (N : P.Normalization) (N' : P'.Normalization)
    (hx : Regular G x) : 0 < N.ratio N' x := div_pos (N'.toralPositive x hx) (N.toralPositive x hx)

/-- The kernel change written only in terms of the toral normalization ratios. -/
theorem iHat_change_ratio (hKC : KernelChangeStatement.{u}) (hP : P.IsKernel) (hP' : P'.IsKernel)
    (N : P.Normalization) (N' : P'.Normalization) (τ : Space G ≃ₗ[F] Space G)
    (hτ : ∀ v w, ψ'.complex (P'.pairing.form v w) = ψ.complex (P.pairing.form v (τ w)))
    {w : Space G} (hx : Regular G x) (hw : Regular G w) :
    P'.iHat x w = (↑(N.ratio N' w / N.ratio N' x) : ℂ) * P.iHat (τ x) w := by
  obtain ⟨r, hr, hi⟩ := ((hKC G ψ ψ' P P' hP hP').2 τ hτ).2
  let c := fun t => N'.b t * r t / N.b t
  have hc : ∀ t (ht : Regular G t), 0 < c t ∧
      (P'.measures t ht).dh = ENNReal.ofReal (c t) • (P.measures t ht).dh := by
    intro t ht
    obtain ⟨-, -, hp, -, hd, -⟩ := hr t ht
    exact ⟨div_pos (mul_pos (N'.toralPositive t ht) hp) (N.toralPositive t ht),
      torus_measure_change hP' N N' ht hp hd⟩
  have hrx := (hr x hx).2.2.1
  have hrw := (hr w hw).2.2.1
  have he : c w * r x / (c x * r w) = N.ratio N' w / N.ratio N' x := by
    dsimp [c, Kernel.Normalization.ratio]
    rw [mul_div_right_comm (N'.b w), mul_div_right_comm (N'.b x)]
    rw [mul_assoc, mul_assoc, mul_comm (r w), mul_div_mul_right _ _ (mul_pos hrx hrw).ne']
  rw [hi c hc x w hx hw, he]

end Langlands.Endoscopy.LieKernel
