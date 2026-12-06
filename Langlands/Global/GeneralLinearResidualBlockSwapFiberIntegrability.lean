import Langlands.Global.GeneralLinearResidualBlockSwapFiberIntegrals

/-! # Integrability of local fibers of an integrable adelic block-matrix function -/

noncomputable section

open MeasureTheory NumberField
open scoped ENNReal

set_option autoImplicit false

universe u

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairEisenstein (integralOutside)
open CuspidalPairEisenstein.OpenCellExhaustion

/-- For a function invariant under a measurable subgroup of Haar measure one, the
integral of its extended norm is the sum of its norms over coset representatives. -/
private theorem lintegral_enorm_eq_tsum_of_addSubgroup_invariant {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd G] (H : AddSubgroup G) [Countable (G ⧸ H)]
    (haar : Measure G) [haar.IsAddLeftInvariant] (hH : MeasurableSet (H : Set G))
    (hhaar : haar (H : Set G) = 1) (f : G → ℂ)
    (hinv : ∀ x z, z ∈ H → f (x + z) = f x) :
    ∫⁻ x, ‖f x‖ₑ ∂haar = ∑' q : G ⧸ H, ‖f (Quotient.out q)‖ₑ := by
  let cell (q : G ⧸ H) : Set G := {x | QuotientAddGroup.mk x = q}
  have hpre (q : G ⧸ H) :
      cell q = (fun x => -Quotient.out q + x) ⁻¹' (H : Set G) := by
    ext x
    change (QuotientAddGroup.mk x : G ⧸ H) = q ↔ -Quotient.out q + x ∈ H
    have hq : (QuotientAddGroup.mk (Quotient.out q) : G ⧸ H) = q := Quotient.out_eq q
    rw [← QuotientAddGroup.eq, hq, eq_comm]
  have hmeas (q : G ⧸ H) : MeasurableSet (cell q) := by
    rw [hpre]
    exact measurable_const_add _ hH
  have hdis : Pairwise (fun q q' => Disjoint (cell q) (cell q')) := by
    intro q q' hne
    exact Set.disjoint_left.mpr fun _ h h' => hne (h.symm.trans h')
  have hunion : (⋃ q, cell q) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨QuotientAddGroup.mk x, rfl⟩
  have hint (q : G ⧸ H) : ∫⁻ x in cell q, ‖f x‖ₑ ∂haar = ‖f (Quotient.out q)‖ₑ := by
    have himage : cell q = (Quotient.out q + ·) '' (H : Set G) := by
      rw [hpre]
      ext x
      constructor
      · intro hx
        exact ⟨-Quotient.out q + x, hx, add_neg_cancel_left _ _⟩
      · rintro ⟨z, hz, rfl⟩
        simpa only [Set.mem_preimage, neg_add_cancel_left] using hz
    rw [himage, ← (measurePreserving_add_left haar (Quotient.out q)).setLIntegral_comp_emb
      (measurableEmbedding_addLeft _) (fun x => ‖f x‖ₑ) _]
    rw [setLIntegral_congr_fun (g := fun _ => ‖f (Quotient.out q)‖ₑ) hH
      (fun z hz => by simp only [hinv (Quotient.out q) z hz]),
      setLIntegral_const, hhaar, mul_one]
  rw [← setLIntegral_univ, ← hunion, lintegral_iUnion hmeas hdis]
  exact tsum_congr hint

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "Mat" => Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)
local notation "LocalMat" v:max =>
  Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)

private local instance : MeasurableSpace Mat := borel Mat
private local instance : BorelSpace Mat := ⟨rfl⟩
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩
private local instance (v : FinitePlace F) : SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v

/-- The sum of the extended norms of a local kernel over the chosen representatives
`Quotient.out y` of the cosets of the integral matrices. -/
def localCosetNormSum (v : FinitePlace F) (k : LocalMat v → ℂ) : ℝ≥0∞ :=
  ∑' y : LocalQuotient r t v, ‖k (Quotient.out y)‖ₑ

/-- A local kernel invariant under integral translations has extended-norm integral
equal to the sum of its norms over representatives of the integral cosets. -/
theorem lintegral_enorm_localBlockSwap (v : FinitePlace F) {k : LocalMat v → ℂ}
    (hinv : ∀ X Y : LocalMat v, (∀ i j, Y i j ∈ v.adicCompletionIntegers F) →
      k (X + Y) = k X) :
    ∫⁻ X, ‖k X‖ₑ ∂localBlockSwapMeasure r t v = localCosetNormSum v k :=
  lintegral_enorm_eq_tsum_of_addSubgroup_invariant
    (Shahidi.integralMatrices (CompletionPadic.padicField v) (t + 1) (r + 1))
    (localBlockSwapMeasure r t v) (isOpen_integralMatrices r t v).measurableSet
    (localBlockSwapMeasure_integralMatrices r t v) k
    (fun X Y hY => hinv X Y ((mem_integralMatrices_iff r t v Y).1 hY))

/-- For an integrable adelic function, almost every base point outside `A` has summable
norms over the translates by the local coset representatives at `v ∉ A`. -/
theorem ae_tsum_enorm_localTranslate_lt_top (haar : Measure Mat) [haar.IsAddLeftInvariant]
    (A : Finset (FinitePlace F)) (v : FinitePlace F) (hv : v ∉ A)
    {f : Mat → ℂ} (hf : Integrable f haar) :
    ∀ᵐ Z ∂haar.restrict (integralOutside F r t A),
      localCosetNormSum v (blockSwapLocalFiber v f Z) < ∞ := by
  let U := integralOutside F r t A
  let translate (y : LocalQuotient r t v) (Z : Mat) := localMatrix v (Quotient.out y) + Z
  have hpres (y : LocalQuotient r t v) :
      MeasurePreserving (translate y) (haar.restrict U) (haar.restrict (cell r t A v y)) :=
    (measurePreserving_add_left haar _).restrict_image_emb (measurableEmbedding_addLeft _) U
  have hmeas (y : LocalQuotient r t v) :
      AEMeasurable (fun Z => ‖f (translate y Z)‖ₑ) (haar.restrict U) :=
    ((hf.integrableOn (s := cell r t A v y)).aestronglyMeasurable.comp_measurePreserving
      (hpres y)).enorm
  have hnorm (y : LocalQuotient r t v) :
      ∫⁻ Z in U, ‖f (translate y Z)‖ₑ ∂haar = ∫⁻ Z in cell r t A v y, ‖f Z‖ₑ ∂haar :=
    (hpres y).lintegral_comp_emb (measurableEmbedding_addLeft _) fun Z => ‖f Z‖ₑ
  have hfinite : ∫⁻ Z in U, (∑' y, ‖f (translate y Z)‖ₑ) ∂haar ≠ ∞ := by
    rw [lintegral_tsum hmeas]
    simp_rw [hnorm]
    rw [← lintegral_iUnion (measurableSet_cell A v) (pairwise_disjoint_cell r t A v hv),
      iUnion_cell r t A v hv]
    exact (hf.integrableOn (s := integralOutside F r t (Finset.cons v A hv))).hasFiniteIntegral.ne
  exact ae_lt_top' (AEMeasurable.tsum hmeas) hfinite

/-- An integrable adelic block-matrix function has integrable local fibers at almost
every base point outside `A`, provided these fibers are measurable and invariant under
integral translations. -/
theorem ae_integrable_blockSwapLocalFiber (haar : Measure Mat) [haar.IsAddLeftInvariant]
    (A : Finset (FinitePlace F)) (v : FinitePlace F) (hv : v ∉ A)
    {f : Mat → ℂ} (hf : Integrable f haar)
    (hfib : ∀ᵐ Z ∂haar.restrict (integralOutside F r t A),
      AEStronglyMeasurable (blockSwapLocalFiber v f Z) (localBlockSwapMeasure r t v) ∧
      ∀ X Y : LocalMat v, (∀ i j, Y i j ∈ v.adicCompletionIntegers F) →
        blockSwapLocalFiber v f Z (X + Y) = blockSwapLocalFiber v f Z X) :
    ∀ᵐ Z ∂haar.restrict (integralOutside F r t A),
      Integrable (blockSwapLocalFiber v f Z) (localBlockSwapMeasure r t v) := by
  filter_upwards [hfib, ae_tsum_enorm_localTranslate_lt_top haar A v hv hf] with Z hZ hsum
  refine ⟨hZ.1, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_enorm_localBlockSwap v hZ.2]
  exact hsum

end Langlands.Global.GeneralLinearResidual
