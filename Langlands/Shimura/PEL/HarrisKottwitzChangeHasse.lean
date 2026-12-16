import Langlands.Shimura.PEL.HarrisKottwitzChangeAmbient
import Langlands.Shimura.PEL.HarrisKottwitzVirtualLocalization

/-! # Hasse parameters for prescribed local differences of virtual polarizations -/

noncomputable section

open NumberField Langlands.CentralSimple Langlands.Global Langlands.GroupScheme
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzGlobal
open scoped TensorProduct NumberField

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open private regularRationalUnits_commute regularExtendedUnits_commute
  from Langlands.Shimura.PEL.HarrisKottwitzRegularStableFibre

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n} {γ : D.rationalInvolution.similitudes}
  {p : ℕ} [Fact p.Prime]

local notation "σ" => D.rationalInvolution
local notation "B" => VirtualChange (D := D) γ
local notation "δ" => VirtualDifferences (D := D) γ p

variable (hD : D.IsDivision) (hreg : IsRegularRational D γ)

namespace VirtualDifferences

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

include hD hreg in
private theorem test_iff (v : Place ℚ) (F : Type) [Field F] [Algebra ℚ F]
    (e : placeCompletion ℚ v ≃ₐ[ℚ] F) {b₀ d : B} (b : B) (h : b₀.Equivalent F d) :
    b.Equivalent F d ↔ GramRelatedAt (σ) γ (placeCompletion ℚ v) b₀.unit b.unit := by
  have hc := regularExtendedUnits_commute D hD hreg F
  rw [VirtualChange.equivalent_iff_gramRelated] at h ⊢
  constructor
  · intro hb
    exact GramRelatedAt.map e.symm.toAlgHom (GramRelated.trans hc h (GramRelated.symm hc hb))
  · intro hb
    exact GramRelated.trans hc (GramRelated.symm hc (hb.map e.toAlgHom)) h

include hD hreg in
/-- A prescribed localization fibre, translated by any one of its elements. -/
theorem localizes_iff_gramRelatedAt {β : δ} {b₀ : B} (h₀ : β.Localizes b₀) (b : B) :
    β.Localizes b ↔ ∀ v : Place ℚ, GramRelatedAt (σ) γ (placeCompletion ℚ v) b₀.unit b.unit := by
  have ha (w : PrimeToFinitePlace p) := test_iff hD hreg (.inr w.val) (FiniteCompletion ℚ w.val)
    ((RingEquiv.refl (FiniteCompletion ℚ w.val)).toRatAlgEquiv) b (h₀.1 w)
  have hp := test_iff hD hreg (.inr (rationalPrimePlace p)) ℚ_[p]
    (rationalPlaceCompletionEquiv p).toAlgEquiv.toRingEquiv.toRatAlgEquiv b h₀.2.1
  have hr (w : NumberField.InfinitePlace ℚ) := test_iff hD hreg (.inl w) ℝ
    (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
      (IsTotallyReal.isReal w)).toRatAlgEquiv b h₀.2.2
  constructor
  · intro hb v
    rcases v with w | w
    · exact (hr w).mp hb.2.2
    by_cases hw : (p : 𝓞 ℚ) ∉ w.asIdeal
    · exact (ha ⟨w, hw⟩).mp (hb.1 _)
    · rw [eq_rationalPrimePlace p (not_not.mp hw)]
      exact hp.mp hb.2.1
  · intro hb
    exact ⟨fun w => (ha w).mpr (hb _), hp.mpr (hb _), (hr Rat.infinitePlace).mpr (hb _)⟩

end VirtualDifferences

namespace VirtualChange

private def translate (hD : D.IsDivision) (hreg : IsRegularRational D γ) (b₀ b : B) : B :=
  ofUnit hD hreg (b₀.unit * b.unit) (b₀.unit_commute.mul_left b.unit_commute) (by
    rw [units_mul, unit_fixed, unit_fixed]
    exact (regularRationalUnits_commute D hD hreg _ _ b.unit_commute b₀.unit_commute).eq)

private def difference (hD : D.IsDivision) (hreg : IsRegularRational D γ) (b₀ b : B) : B :=
  ofUnit hD hreg (b₀.unit⁻¹ * b.unit) (b₀.unit_commute.inv_left.mul_left b.unit_commute) (by
    rw [units_mul, units_inv, unit_fixed, unit_fixed]
    exact (regularRationalUnits_commute D hD hreg _ _ b.unit_commute b₀.unit_commute.inv_left).eq)

include hD hreg in
private theorem localizes_translate {β : δ} {b₀ : B} (h₀ : β.Localizes b₀) (b : B)
    (hb : LocallyGram (σ) γ b.unit) : β.Localizes (translate hD hreg b₀ b) := by
  rw [VirtualDifferences.localizes_iff_gramRelatedAt hD hreg h₀]
  intro v
  have h := (GramRelatedAt.mul_left_iff (τ := σ) (g := γ) (R := placeCompletion ℚ v)
    (x := 1) (y := b.unit) b₀.unit).mpr (hb v)
  rw [mul_one] at h
  exact h

include hD hreg in
private theorem locallyGram_difference {β : δ} {b₀ b : B} (h₀ : β.Localizes b₀)
    (hb : β.Localizes b) : LocallyGram (σ) γ (difference hD hreg b₀ b).unit := by
  rw [VirtualDifferences.localizes_iff_gramRelatedAt hD hreg h₀] at hb
  intro v
  have h := (GramRelatedAt.mul_left_iff (τ := σ) (g := γ) (R := placeCompletion ℚ v)
    (x := b₀.unit) (y := b.unit) b₀.unit⁻¹).mpr (hb v)
  rw [inv_mul_cancel] at h
  exact h

variable [IsScalarTower E K A] [IsScalarTower ℚ K A] [IsScalarTower ℚ E K] [Module.Finite ℚ A]
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "H" => NumberFieldHasseKernel ℚ D.rationalGroupScheme
local notation "Hrel" => NumberFieldHasseKernel.Relative (rationalCentralizer D γ).hom

private def liftOf (hD : D.IsDivision) (hreg : IsRegularRational D γ) (r : Hrel) : LocalGramLift D γ :=
  (LocalGramLift.relative_surjective hD hreg r).choose

omit [IsScalarTower E K A] [IsScalarTower ℚ E K] [Module.Finite ℚ A] in
include hD hreg in
private theorem relative_liftOf (r : Hrel) : (liftOf hD hreg r).relative hD hreg = r :=
  (LocalGramLift.relative_surjective hD hreg r).choose_spec

/-- A family of rational changes, based at a single solution of the local conditions. -/
def hasseChange (hD : D.IsDivision) (hreg : IsRegularRational D γ)
    (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) (b₀ : B) (i : H × Hrel) : B :=
  translate hD hreg b₀ (LocalGramLift.change hD hreg
    ((D.harrisRegularFormHasseEquiv C hD).symm i.1) (liftOf hD hreg i.2))

include hD hreg C in
theorem hasseChange_localizes {β : δ} {b₀ : B} (h₀ : β.Localizes b₀) (i : H × Hrel) :
    β.Localizes (hasseChange hD hreg C b₀ i) :=
  localizes_translate hD hreg h₀ _ (LocalGramLift.change_locallyGram hD hreg _ _)

include hD hreg C in
theorem hasseChange_equivalent_iff (b₀ : B) (i j : H × Hrel) :
    (hasseChange hD hreg C b₀ i).Equivalent ℚ (hasseChange hD hreg C b₀ j) ↔ i = j := by
  let e := D.harrisRegularFormHasseEquiv C hD
  let b := fun k : H × Hrel => LocalGramLift.change hD hreg (e.symm k.1) (liftOf hD hreg k.2)
  rw [equivalent_rat_iff_gramRelated]
  change GramRelated (σ) γ (b₀.unit * (b i).unit) (b₀.unit * (b j).unit) ↔ _
  rw [GramRelated.mul_left_iff, ← equivalent_rat_iff_gramRelated]
  unfold b
  rw [LocalGramLift.change_equivalent_iff hD hreg C, relative_liftOf, relative_liftOf,
    Equiv.apply_eq_iff_eq, Prod.ext_iff]

include hD hreg C in
theorem exists_equivalent_hasseChange {β : δ} {b₀ b : B} (h₀ : β.Localizes b₀)
    (hb : β.Localizes b) : ∃ i : H × Hrel, b.Equivalent ℚ (hasseChange hD hreg C b₀ i) := by
  let d := difference hD hreg b₀ b
  obtain ⟨q, x, hx⟩ := LocalGramLift.exists_change hD hreg d (locallyGram_difference hD hreg h₀ hb)
  let e := D.harrisRegularFormHasseEquiv C hD
  let r := x.relative hD hreg
  let y := liftOf hD hreg r
  have hy : (LocalGramLift.change hD hreg q x).Equivalent ℚ
      (LocalGramLift.change hD hreg (e.symm (e q)) y) :=
    (LocalGramLift.change_equivalent_iff hD hreg C _ _ _ _).mpr
      ⟨(e.symm_apply_apply q).symm, (relative_liftOf hD hreg r).symm⟩
  refine ⟨(e q, r), ?_⟩
  rw [equivalent_rat_iff_gramRelated] at hx hy ⊢
  have h := (GramRelated.trans (regularRationalUnits_commute D hD hreg) hx hy).mul_left b₀.unit
  have hd : b₀.unit * d.unit = b.unit := mul_inv_cancel_left _ _
  rw [hd] at h
  exact h

end VirtualChange
end Langlands.Shimura.PEL.KottwitzPointCount
