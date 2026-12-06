import Langlands.Group.GL.ComplexSphericalIntertwining
import Langlands.Representation.Shahidi.BlockInversionCoordinates

/-! # The rectangular coordinates of the spherical block-swap integral -/

noncomputable section

open MeasureTheory

namespace Langlands.Shahidi

open GeneralLinear GeneralLinear.ComplexSpherical

section Measure

variable {F : Type*} [MeasurableSpace F]

/-- Product of the entry measures on the rectangular matrices for the block swap
with source block sizes `a` and `b`. -/
def blockSwapMatrixMeasure (a b : ℕ) (μF : Measure F) :
    Measure (Matrix (Fin b) (Fin a) F) :=
  Measure.pi fun _ : Fin b => Measure.pi fun _ : Fin a => μF

/-- Uncurrying and relabelling the entries by the roots of the integration unipotent. -/
def blockSwapRootCoordinates (a b : ℕ) :
    Matrix (Fin b) (Fin a) F ≃ᵐ (InversionRoot (blockWeylPermutation a b)⁻¹ → F) :=
  (MeasurableEquiv.curry (Fin b) (Fin a) F).symm.trans
    (MeasurableEquiv.arrowCongr' (intertwiningRootEquiv a b) (MeasurableEquiv.refl F))

theorem measurePreserving_blockSwapRootCoordinates (a b : ℕ) (μF : Measure F) [SigmaFinite μF] :
    MeasurePreserving (blockSwapRootCoordinates a b) (blockSwapMatrixMeasure a b μF)
      (Measure.pi fun _ : InversionRoot (blockWeylPermutation a b)⁻¹ => μF) := by
  let e := (MeasurableEquiv.curry (Fin b) (Fin a) F).symm
  have hc : MeasurePreserving e (blockSwapMatrixMeasure a b μF)
      (Measure.pi fun _ : Fin b × Fin a => μF) := by
    refine ⟨e.measurable, (Measure.pi_eq (μ := fun _ : Fin b × Fin a => μF) ?_).symm⟩
    intro s hs
    change (Measure.map e (Measure.pi fun _ : Fin b => Measure.pi fun _ : Fin a => μF))
      (Set.pi Set.univ s) = _
    rw [Measure.map_apply e.measurable (MeasurableSet.pi Set.countable_univ fun i _ => hs i)]
    rw [show e ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun i => Set.pi Set.univ (fun j => s (i, j))) by
      ext f
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Prod.forall]
      rfl]
    simp only [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : Fin b × Fin a => μF (s p))).symm
  exact (measurePreserving_arrowCongr' (fun _ => μF) (fun _ => μF) (intertwiningRootEquiv a b)
    (MeasurableEquiv.refl F) (fun _ => MeasurePreserving.id μF)).comp hc

end Measure

section Integral

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
  {a b : ℕ}

attribute [local instance] HarmonicAnalysis.GeneralLocalField.secondCountableTopology

omit [BorelSpace F] in
private theorem intertwiningIntegrand_blockSwap (Φ : GeneralLinear (a + (b + 1)) F → ℂ)
    (y : GeneralLinear (a + (b + 1)) F) (X : Matrix (Fin (b + 1)) (Fin a) F) :
    ComplexSpherical.intertwiningIntegrand (blockWeylPermutation a (b + 1))⁻¹ Φ y
        (blockSwapRootCoordinates a (b + 1) X) =
      Φ (blockWeyl a (b + 1) F * intertwiningUnipotent a (b + 1) F X * y) := by
  change Φ ((permutation _ F (blockWeylPermutation a (b + 1))⁻¹)⁻¹ *
      ((inversionCoordinates _).symm (fun p => X ((intertwiningRootEquiv a (b + 1)).symm p).1
        ((intertwiningRootEquiv a (b + 1)).symm p).2)).val * y) = _
  rw [permutation_inv, inv_inv, inversionCoordinates_symm_eq_intertwiningUnipotent]
  rfl

omit [BorelSpace F] in
/-- The intertwining integral for the two-block permutation in rectangular coordinates. -/
theorem intertwining_blockSwap_matrix (μF : Measure F) [SigmaFinite μF]
    (Φ : GeneralLinear (a + (b + 1)) F → ℂ) (y : GeneralLinear (a + (b + 1)) F) :
    intertwining μF (blockWeylPermutation a (b + 1))⁻¹ Φ y =
      ∫ X, Φ (blockWeyl a (b + 1) F * intertwiningUnipotent a (b + 1) F X * y)
        ∂blockSwapMatrixMeasure a (b + 1) μF := by
  calc
    _ = ∫ X, ComplexSpherical.intertwiningIntegrand (blockWeylPermutation a (b + 1))⁻¹ Φ y
        (blockSwapRootCoordinates a (b + 1) X) ∂blockSwapMatrixMeasure a (b + 1) μF :=
      ((measurePreserving_blockSwapRootCoordinates a (b + 1) μF).integral_comp'
        (ComplexSpherical.intertwiningIntegrand (blockWeylPermutation a (b + 1))⁻¹ Φ y)).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (intertwiningIntegrand_blockSwap Φ y))

/-- Absolute convergence in rectangular coordinates under the spherical root condition. -/
theorem integrable_blockSwap_spherical (μF : Measure F) [μF.IsAddHaarMeasure]
    {π : Fˣ} (hπ : FML.ord F (π : F) = 1) {χ : ExponentCharacter (a + b)}
    (hχ : PositiveSpherical.RootCondition F (blockWeylPermutation a (b + 1))⁻¹
      (normCharacter χ)) (y : GeneralLinear (a + (b + 1)) F) :
    Integrable (fun X => spherical hπ χ
      (blockWeyl a (b + 1) F * intertwiningUnipotent a (b + 1) F X * y))
      (blockSwapMatrixMeasure a (b + 1) μF) := by
  have hμ := measurePreserving_blockSwapRootCoordinates a (b + 1) μF
  have hi := integrable_intertwining_spherical hπ μF (blockWeylPermutation a (b + 1))⁻¹ hχ y
  exact (hμ.integrable_comp_of_integrable hi).congr
    (Filter.Eventually.of_forall
      (intertwiningIntegrand_blockSwap (a := a) (b := b) (spherical hπ χ) y))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] in
/-- An entrywise integral matrix produces an element of the standard maximal compact. -/
theorem intertwiningUnipotent_mem_maximalCompact (X : Matrix (Fin (b + 1)) (Fin a) F)
    (hX : ∀ i j, X i j ∈ (ValuativeRel.valuation F).integer) :
    intertwiningUnipotent a (b + 1) F X ∈ PositiveSpherical.maximalCompact F (a + b) := by
  have entries (Y : Matrix (Fin (b + 1)) (Fin a) F)
      (hY : ∀ i j, Y i j ∈ (ValuativeRel.valuation F).integer)
      (i j : Fin (a + (b + 1))) :
      intertwiningUnipotent a (b + 1) F Y i j ∈ (ValuativeRel.valuation F).integer := by
    obtain ⟨i, rfl⟩ := (finCongr (Nat.add_comm (b + 1) a)).surjective i
    obtain ⟨j, rfl⟩ := (finCongr (Nat.add_comm (b + 1) a)).surjective j
    change upper (b + 1) a F Y i j ∈ _
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · rw [upper_first_first]
      split <;> simp
    · rw [upper_first_second]
      exact hY _ _
    · simp
    · rw [upper_second_second]
      split <;> simp
  rw [PositiveSpherical.maximalCompact, Conductor.mem_integralSubgroup,
    ← intertwiningUnipotent_neg]
  exact ⟨entries X hX, entries (-X) (fun i j => neg_mem (hX i j))⟩

omit [MeasurableSpace F] [BorelSpace F] in
/-- The kernel evaluated at the identity is unchanged by integral translations of the
rectangular coordinate. -/
theorem blockSwap_spherical_add_integral {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (χ : ExponentCharacter (a + b)) (X Y : Matrix (Fin (b + 1)) (Fin a) F)
    (hY : ∀ i j, Y i j ∈ (ValuativeRel.valuation F).integer) :
    spherical hπ χ (blockWeyl a (b + 1) F * intertwiningUnipotent a (b + 1) F (X + Y)) =
      spherical hπ χ (blockWeyl a (b + 1) F * intertwiningUnipotent a (b + 1) F X) := by
  rw [intertwiningUnipotent_add, ← mul_assoc]
  exact spherical_mul_integral hπ χ _ (intertwiningUnipotent_mem_maximalCompact Y hY)

end Integral

end Langlands.Shahidi
