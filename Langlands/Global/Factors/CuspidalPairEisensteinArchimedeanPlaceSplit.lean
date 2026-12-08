import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanNumeratorStatement
import Langlands.Global.AdelesSecondCountable
import Langlands.Representation.RankinSelberg.Measures

/-! # Fubini over the infinite places in the archimedean open cell -/

noncomputable section

open MeasureTheory NumberField TopologicalSpace
open Langlands.HarmonicAnalysis Langlands.RankinSelberg
open scoped Classical ENNReal

namespace Langlands.Global.CuspidalPairEisenstein.ArchimedeanPlaceSplit

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {F : Type*} [Field F] [NumberField F] {r t : ℕ}

local notation "Places" => InfinitePlace F
local notation "Mat" => Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)
local notation "LocalMat" v:max => Matrix (Fin (t + 1)) (Fin (r + 1)) (InfinitePlace.Completion v)

private local instance (v : Places) : MeasurableSpace v.Completion := borel _
private local instance (v : Places) : BorelSpace v.Completion := ⟨rfl⟩
private local instance (v : Places) : SecondCountableTopology v.Completion :=
  infiniteCompletion_secondCountableTopology F v
private local instance (v : Places) : SecondCountableTopology (LocalMat v) :=
  inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → v.Completion))
private local instance : SecondCountableTopology (InfiniteAdeles F) :=
  infiniteAdeles_secondCountableTopology F
private local instance : MeasurableSpace Mat := borel _
private local instance : BorelSpace Mat := ⟨rfl⟩
private local instance : SecondCountableTopology Mat :=
  inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → InfiniteAdeles F))
private local instance : LocallyCompactSpace Mat :=
  inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → InfiniteAdeles F))

variable (r t) in
/-- The entrywise product of the chosen field Haar measure at `v`. -/
def placeMeasure (μ : (v : Places) → AdditiveHaarMeasure v.Completion) (v : Places) :
    Measure (LocalMat v) :=
  rectangularMeasure (μ v) (t + 1) (r + 1)

private local instance (μ : (v : Places) → AdditiveHaarMeasure v.Completion) (v : Places) :
    (placeMeasure r t μ v).IsAddHaarMeasure := by
  unfold placeMeasure rectangularMeasure
  have : (μ v).measure.IsAddHaarMeasure := (μ v).isAddHaar
  have (_ : Fin (t + 1)) :
      (Measure.pi fun _ : Fin (r + 1) => (μ v).measure).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  exact Measure.pi.isAddHaarMeasure _

private local instance (μ : (v : Places) → AdditiveHaarMeasure v.Completion) (v : Places) :
    SigmaFinite (placeMeasure r t μ v) := by
  have : LocallyCompactSpace (LocalMat v) :=
    inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → v.Completion))
  exact SigmaFinite.of_isFiniteMeasureOnCompacts _

variable (r t) in
/-- Transpose the place index and the two matrix indices. -/
def matrixFamilyEquiv : (∀ v : (Finset.univ : Finset Places), LocalMat v.1) ≃ₜ+ Mat where
  toFun X i j v := X ⟨v, Finset.mem_univ _⟩ i j
  invFun X v i j := X i j v.1
  left_inv X := rfl
  right_inv X := rfl
  map_add' X Y := rfl
  continuous_toFun := by
    refine continuous_pi fun i => continuous_pi fun j => continuous_pi fun v => ?_
    exact (continuous_apply_apply i j).comp
      (continuous_apply (⟨v, Finset.mem_univ _⟩ : (Finset.univ : Finset Places)))
  continuous_invFun := by
    refine continuous_pi fun v => continuous_pi fun i => continuous_pi fun j => ?_
    exact (continuous_apply v.1).comp (continuous_apply_apply i j)

/-- Insert the entries of a matrix at one completion and put zero at the other places. -/
def placeInsertion (v : Places) (X : LocalMat v) : Mat :=
  fun i j => Pi.single v (X i j)

/-- Sum the inserted matrices for a family on a finite set of infinite places. -/
def placeSum (S : Finset Places) (X : ∀ v : S, LocalMat v.1) : Mat :=
  ∑ v : S, placeInsertion v.1 (X v)

theorem matrixFamilyEquiv_eq_placeSum (X : ∀ v : (Finset.univ : Finset Places), LocalMat v.1) :
    matrixFamilyEquiv r t X = placeSum Finset.univ X := by
  ext i j
  funext v
  change X ⟨v, Finset.mem_univ _⟩ i j = (∑ w, placeInsertion w.1 (X w)) i j v
  rw [Matrix.sum_apply]
  change X ⟨v, Finset.mem_univ _⟩ i j =
    (∑ w : (Finset.univ : Finset Places),
      (Pi.single w.1 (X w i j) : (z : Places) → z.Completion)) v
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single (⟨v, Finset.mem_univ v⟩ : (Finset.univ : Finset Places))]
  · exact (Pi.single_eq_same v _).symm
  · intro w _ hw
    exact Pi.single_eq_of_ne (M := fun w : Places => w.Completion)
      (Ne.symm (fun hv => hw (Subtype.ext hv))) _
  · simp

variable (r t) in
/-- The product of the local matrix measures transported to the archimedean matrix space. -/
def placeProductHaar (μ : (v : Places) → AdditiveHaarMeasure v.Completion) : Measure Mat :=
  (Measure.pi fun v : (Finset.univ : Finset Places) => placeMeasure r t μ v.1).map
    (matrixFamilyEquiv (F := F) r t).toHomeomorph.toMeasurableEquiv

private local instance (μ : (v : Places) → AdditiveHaarMeasure v.Completion) :
    (placeProductHaar r t μ).IsAddHaarMeasure := by
  unfold placeProductHaar
  exact ContinuousAddEquiv.isAddHaarMeasure_map _ (matrixFamilyEquiv (F := F) r t)

private local instance : (archimedeanOpenCellHaar F r t).IsAddHaarMeasure := by
  unfold archimedeanOpenCellHaar
  infer_instance

variable (r t) in
/-- The ratio of the two Haar measures on a compact set of nonempty interior. -/
def placeHaarFactor (μ : (v : Places) → AdditiveHaarMeasure v.Completion) (K : PositiveCompacts Mat) :
    ℝ≥0∞ :=
  archimedeanOpenCellHaar F r t (K : Set Mat) / placeProductHaar r t μ (K : Set Mat)

private theorem haar_eq_placeProduct_smul (μ : (v : Places) → AdditiveHaarMeasure v.Completion)
    (K : PositiveCompacts Mat) :
    0 < placeHaarFactor r t μ K ∧ placeHaarFactor r t μ K ≠ ∞ ∧
      archimedeanOpenCellHaar F r t = placeHaarFactor r t μ K • placeProductHaar r t μ := by
  let ν := placeProductHaar r t μ
  let η := archimedeanOpenCellHaar F r t
  let c := Measure.addHaarScalarFactor η ν
  have hc : η = (c : ℝ≥0∞) • ν := Measure.isAddLeftInvariant_eq_smul η ν
  have hνpos : ν (K : Set Mat) ≠ 0 :=
    (Measure.measure_pos_of_nonempty_interior ν K.interior_nonempty).ne'
  have hηpos : η (K : Set Mat) ≠ 0 :=
    (Measure.measure_pos_of_nonempty_interior η K.interior_nonempty).ne'
  have hνtop : ν (K : Set Mat) ≠ ∞ := K.isCompact.measure_ne_top
  have hcK : η (K : Set Mat) = (c : ℝ≥0∞) * ν (K : Set Mat) := by
    rw [hc, Measure.smul_apply, smul_eq_mul]
  have hfactor : placeHaarFactor r t μ K = (c : ℝ≥0∞) := by
    change η (K : Set Mat) / ν (K : Set Mat) = _
    rw [hcK, ENNReal.mul_div_cancel_right hνpos hνtop]
  refine ⟨ENNReal.div_pos hηpos hνtop, ?_, ?_⟩
  · rw [hfactor]
    exact ENNReal.coe_ne_top
  · rw [hfactor]
    exact hc

variable (r t) in
/-- Integrate over matrices at a finite set of infinite places, with offset `Z`. -/
def placeSetIntegral (μ : (v : Places) → AdditiveHaarMeasure v.Completion) (S : Finset Places)
    (G : Mat → ℂ) (Z : Mat) : ℂ :=
  ∫ X, G (placeSum S X + Z) ∂(Measure.pi fun v : S => placeMeasure r t μ v.1)

@[simp] theorem placeSetIntegral_empty (μ : (v : Places) → AdditiveHaarMeasure v.Completion)
    (G : Mat → ℂ) (Z : Mat) : placeSetIntegral r t μ ∅ G Z = G Z := by
  unfold placeSetIntegral
  rw [Measure.pi_of_empty _ (fun v => isEmptyElim v)]
  rw [integral_dirac]
  simp [placeSum]

omit [NumberField F] in
private theorem placeSum_union [DecidableEq Places] {S T : Finset Places} (h : Disjoint S T)
    (X : ∀ v : S, LocalMat v.1) (Y : ∀ v : T, LocalMat v.1) :
    placeSum (S ∪ T) (Equiv.piFinsetUnion (fun v : Places => LocalMat v) h (X, Y)) =
      placeSum S X + placeSum T Y := by
  unfold placeSum
  rw [← Fintype.sum_equiv (Equiv.Finset.union S T h) _ _ (fun _ => rfl), Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Equiv.Finset.union_inl, Equiv.piFinsetUnion_left _ h v.2]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Equiv.Finset.union_inr, Equiv.piFinsetUnion_right _ h v.2]

omit [NumberField F] in
/-- Split off one infinite place. The almost-everywhere integrability of the remaining
integrand permits the same step to be applied repeatedly. -/
theorem placeSetIntegral_insert [DecidableEq Places]
    (μ : (v : Places) → AdditiveHaarMeasure v.Completion) {S : Finset Places} {v : Places}
    (hv : v ∉ S) {G : Mat → ℂ} {Z : Mat}
    (hG : Integrable (fun X => G (placeSum (insert v S) X + Z))
      (Measure.pi fun w : (insert v S : Finset Places) => placeMeasure r t μ w.1)) :
    (∀ᵐ X ∂placeMeasure r t μ v,
      Integrable (fun Y => G (placeSum S Y + (placeInsertion v X + Z)))
        (Measure.pi fun w : S => placeMeasure r t μ w.1)) ∧
    placeSetIntegral r t μ (insert v S) G Z =
      ∫ X, placeSetIntegral r t μ S G (placeInsertion v X + Z) ∂placeMeasure r t μ v := by
  rw [Finset.insert_eq] at hG ⊢
  let h := Finset.disjoint_singleton_left.mpr hv
  let e := MeasurableEquiv.piFinsetUnion (π := fun w : Places => LocalMat w) h
  let e₁ : LocalMat v ≃ᵐ (∀ w : ({v} : Finset Places), LocalMat w.1) :=
    (MeasurableEquiv.piUnique (fun w : ({v} : Finset Places) => LocalMat w.1)).symm
  let E := (e₁.prodCongr (MeasurableEquiv.refl (∀ w : S, LocalMat w.1))).trans e
  have h₁ : MeasurePreserving e₁ (placeMeasure r t μ v)
      (Measure.pi fun w : ({v} : Finset Places) => placeMeasure r t μ w.1) :=
    (measurePreserving_piUnique (fun w : ({v} : Finset Places) => placeMeasure r t μ w.1)).symm _
  have hE : MeasurePreserving E
      ((placeMeasure r t μ v).prod (Measure.pi fun w : S => placeMeasure r t μ w.1))
      (Measure.pi fun w : ({v} ∪ S : Finset Places) => placeMeasure r t μ w.1) :=
    (measurePreserving_piFinsetUnion h (placeMeasure r t μ)).comp (h₁.prod (MeasurePreserving.id _))
  let H := fun X => G (placeSum ({v} ∪ S) X + Z)
  have heq : H ∘ E = fun p => G (placeSum S p.2 + (placeInsertion v p.1 + Z)) := by
    funext p
    change G (placeSum ({v} ∪ S)
      (Equiv.piFinsetUnion (fun w : Places => LocalMat w) h (e₁ p.1, p.2)) + Z) = _
    rw [placeSum_union h]
    have hs : placeSum {v} (e₁ p.1) = placeInsertion v p.1 := by
      unfold placeSum
      rw [Fintype.sum_unique]
      rfl
    rw [hs]
    congr 1
    abel
  have hprod := (hE.integrable_comp_emb E.measurableEmbedding).mpr hG
  change Integrable (H ∘ E) _ at hprod
  rw [heq] at hprod
  refine ⟨hprod.prod_right_ae, ?_⟩
  unfold placeSetIntegral
  rw [← hE.integral_comp' H]
  change (∫ p, (H ∘ E) p ∂_) = _
  rw [heq]
  exact integral_prod _ hprod

variable (r t) in
/-- Every integrable function on the full archimedean open cell can be integrated in its
single-place coordinates, scaled by the ratio of the Haar measures. -/
def ArchimedeanOpenCellFubini : Prop :=
  ∀ (μ : (v : Places) → AdditiveHaarMeasure v.Completion) (K : PositiveCompacts Mat),
    0 < (placeHaarFactor r t μ K).toReal ∧
    ∀ (G : Mat → ℂ), Integrable G (archimedeanOpenCellHaar F r t) →
      Integrable (fun X => G (placeSum Finset.univ X))
        (Measure.pi fun v : (Finset.univ : Finset Places) => placeMeasure r t μ v.1) ∧
      (∫ X, G X ∂archimedeanOpenCellHaar F r t) =
        (placeHaarFactor r t μ K).toReal • placeSetIntegral r t μ Finset.univ G 0

theorem archimedeanOpenCell_fubini : ArchimedeanOpenCellFubini (F := F) r t := by
  intro μ K
  obtain ⟨hpos, htop, hHaar⟩ := haar_eq_placeProduct_smul μ K
  refine ⟨ENNReal.toReal_pos hpos.ne' htop, ?_⟩
  intro G hG
  let e := (matrixFamilyEquiv (F := F) r t).toHomeomorph.toMeasurableEquiv
  have hcomp : G ∘ e = fun X => G (placeSum Finset.univ X) := by
    funext X
    exact congrArg G (matrixFamilyEquiv_eq_placeSum X)
  have hG' : Integrable G (placeProductHaar r t μ) :=
    (integrable_smul_measure hpos.ne' htop).mp (hHaar ▸ hG)
  refine ⟨hcomp ▸ (integrable_map_equiv e G).mp hG', ?_⟩
  rw [hHaar, integral_smul_measure, placeProductHaar, integral_map_equiv]
  simp only [placeSetIntegral, add_zero, ← hcomp, e]
  rfl

end Langlands.Global.CuspidalPairEisenstein.ArchimedeanPlaceSplit
