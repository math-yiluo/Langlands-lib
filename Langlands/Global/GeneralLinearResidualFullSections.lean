import Langlands.Global.GeneralLinearResidualFullSemilocal
import Langlands.Global.Factors.CuspidalPairEisensteinJointSeparation

/-! # Joint local sections with arbitrary multiplicity at infinity -/
noncomputable section
open scoped TensorProduct Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
namespace Langlands.Global.GeneralLinearResidual
open Automorphic AdelicBlockParabolic FiniteAdelicGL FiniteTensor NumberField PrimitiveAdelicHeight
open CuspidalPairFunctionalEquation CuspidalPairEisenstein CuspidalPairEisenstein.Oneplace
open CuspidalPairEisenstein.Semilocal Shahidi
open private sourceAction sourceAction_apply finite_doubleCoset exists_sourceSection localData
  from Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalSection

universe u w
variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r t : ℕ}
attribute [local instance] presentationTensorRationalGroup presentationTensorContinuousGroup
  presentationTensorSmoothGroup presentationTensorFormsGroup presentationTensorStableGroup
  presentationTensorSpaceGroup presentationTensorFiniteSpaceGroup
variable {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}

private theorem extend_components {ι : Type*} {S : Finset ι} (P Q : ι → Prop)
    (hp : ∀ i : S, P i.1) (hq : ∀ i : S, Q i.1)
    (h : ∀ i ∉ S, P i ∧ Q i) : ∀ i, P i ∧ Q i := by
  intro i
  by_cases hi : i ∈ S
  · exact ⟨hp ⟨i, hi⟩, hq ⟨i, hi⟩⟩
  exact h i hi

/-- Outside the exceptional set the component hypotheses follow from the
unramified data of the presentation. -/
theorem hasIrreducibleAdmissibleComponents_of_finset (D : CuspidalSpectralPresentation.{u,w} T)
    {S : Finset (FinitePlace F)} (hD : D.exceptional ⊆ S)
    (hI : ∀ v : S, (D.localComponent v.1).IsIrreducible)
    (hA : ∀ v : S, (D.localComponent v.1).IsAdmissible) : HasIrreducibleAdmissibleComponents D := by
  refine extend_components (S := S) (fun v => (D.localComponent v).IsIrreducible)
    (fun v => (D.localComponent v).IsAdmissible) hI hA ?_
  intro v hv
  have h : v ∉ D.exceptional := fun h' => hv (hD h')
  exact ⟨(D.presentation.localComponent_isIrreducible_iff D.finiteSlice.nonzero v).mpr
    (D.unramified.irreducible v h),
    (D.presentation.localComponent_isAdmissible_iff D.finiteSlice.nonzero v).mpr
    (D.unramified.admissible v h)⟩

variable (D : CuspidalSpectralPresentation.{u,w} T)
  (Dd : CuspidalSpectralPresentation.{u,w} (dualRealization T'))
  (hD : HasIrreducibleAdmissibleComponents D) (hDd : HasIrreducibleAdmissibleComponents Dd)
  (S : Finset (FinitePlace F))

local notation "Bv" => Shahidi.UnramifiedSection.shape r t
local notation "N" => (r + t + 2)
local notation "Nv" => (r + 1 + (t + 1))
local notation "S₁" => T.realization.toFiniteRealization
local notation "S₂" => OperatorRealization.toFiniteRealization (CuspidalOperatorRealization.realization (dualRealization T'))

/-- The normalized semilocal slice pulled back along the full separation equivalence. -/
def fullSeparatedSlice (hD : HasIrreducibleAdmissibleComponents D)
    (hDd : HasIrreducibleAdmissibleComponents Dd) (S : Finset (FinitePlace F))
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    (s : ℂ) (k₀ : standardCompact F N)
    (y : ∀ v : S, FiniteLocalGL F Nv v.1) :
    (⨂[ℂ] a : S, PairSpace D Dd a.1) ⊗[ℂ]
      (⨂[ℂ] i, pairCarrier (fullSemilocalTail D S) (fullSemilocalTail Dd S) i) :=
  (fullSeparationEquiv D Dd hD hDd S).symm (normalizedSemilocalSlice S hφ (hasFiniteSliceSpan_whole hφ) s k₀ y)

private theorem fullSeparatedSlice_covariant {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    (s : ℂ) (k₀ : standardCompact F N)
    (v : S) (p : (Bv).parabolic (FiniteCompletion F v.1))
    (y : ∀ v : S, FiniteLocalGL F Nv v.1) :
    fullSeparatedSlice D Dd hD hDd S hφ s k₀ (Function.update y v (p.val * y v)) =
      (Induction.TensorSections.slot (X := fun a : S => PairSpace D Dd a.1) v
        (sourceAction D Dd v.1 s p)).rTensor _ (fullSeparatedSlice D Dd hD hDd S hφ s k₀ y) := by
  let l := (Bv).leviProjection (FiniteCompletion F v.1) p
  let c := sourceCovarianceScalar v.1 s p
  let A := (Bv).blockTensor (pairFamily (SmoothRep.representation (D.localFactor v.1))
    (SmoothRep.representation (Dd.localFactor v.1))) l
  let e := fullSeparationEquiv D Dd hD hDd S
  let Q := ⨂[ℂ] i, pairCarrier (fullSemilocalTail D S) (fullSemilocalTail Dd S) i
  let R := Induction.TensorSections.slot (X := fun a : S => PairSpace D Dd a.1) v A
  let z := fullSeparatedSlice D Dd hD hDd S hφ s k₀ y
  have hsrc : sourceAction D Dd v.1 s p = c • A :=
    LinearMap.ext fun x => sourceAction_apply D Dd v.1 s p x
  have hz : e z = normalizedSemilocalSlice S hφ (hasFiniteSliceSpan_whole hφ) s k₀ y := e.apply_symm_apply _
  have hact : e (R.rTensor Q z) = finiteSliceAction S₁ S₂ v.1 l (e z) :=
    fullSeparationEquiv_action D Dd hD hDd S v l z
  calc
    _ = e.symm (c • finiteSliceAction S₁ S₂ v.1 l (e z)) :=
      congrArg e.symm ((normalizedSemilocalSlice_covariant S hφ (hasFiniteSliceSpan_whole hφ) s k₀ v p y).trans
        (congrArg (fun w => c • finiteSliceAction S₁ S₂ v.1 l w) hz.symm))
    _ = c • e.symm (finiteSliceAction S₁ S₂ v.1 l (e z)) := map_smul e.symm c _
    _ = c • R.rTensor Q z := congrArg (c • ·) (e.symm_apply_eq.mpr hact.symm)
    _ = (c • R).rTensor Q z :=
      ((LinearMap.congr_fun (LinearMap.rTensor_smul Q c R) z).trans
        (LinearMap.smul_apply c (R.rTensor Q) z)).symm
    _ = (Induction.TensorSections.slot (X := fun a : S => PairSpace D Dd a.1) v (c • A)).rTensor Q z :=
      congrArg (fun f => f.rTensor Q z) (Induction.TensorSections.slot_smul v c A).symm
    _ = _ := congrArg (fun f =>
        (Induction.TensorSections.slot (X := fun a : S => PairSpace D Dd a.1) v f).rTensor Q z)
        hsrc.symm


/-- The separated slice is a finite sum of Shahidi source tensors with
coefficients in the complement, including both multiplicity spaces. -/
theorem exists_fullSemilocalSections {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    (s : ℂ) (k₀ : standardCompact F N)
    (hk₀ : ∀ v ∈ S, comp F N v k₀.val = 1) :
    ∃ (d : ℕ) (f : Fin d → ∀ v : S, PadicSourceSpace D Dd v.1 s)
      (q : Fin d → ⨂[ℂ] i, pairCarrier (fullSemilocalTail D S) (fullSemilocalTail Dd S) i), ∀ y,
      fullSeparatedSlice D Dd hD hDd S hφ s k₀ y =
        ∑ k, PiTensorProduct.tprod ℂ (fun v : S =>
          (localData v.1).shahidiSourceEval (Nat.succ_pos r) (Nat.succ_pos t) s
            (SmoothRep.representation (D.localFactor v.1))
            (SmoothRep.representation (Dd.localFactor v.1)) (f k v) (y v)) ⊗ₜ[ℂ] q k := by
  refine (normalizedSemilocalSlice_right_invariant S hφ (hasFiniteSliceSpan_whole hφ) s k₀ hk₀).elim fun J h => ?_
  have hJ := h.2
  have : ∀ v : S, Finite (DoubleCoset.Quotient
      (((Bv).parabolic (FiniteCompletion F v.1) : Subgroup (FiniteLocalGL F Nv v.1)) :
        Set (FiniteLocalGL F Nv v.1))
      ((J v).toSubgroup : Set (FiniteLocalGL F Nv v.1))) :=
    fun v => finite_doubleCoset v.1 (J v)
  have hex := Induction.TensorSections.exists_sum_tprod_sections
    (G := fun v : S => FiniteLocalGL F Nv v.1)
    (fun v => (Bv).parabolic (FiniteCompletion F v.1)) (fun v => (J v).toSubgroup)
    (X := fun v : S => PairSpace D Dd v.1) (fun v => sourceAction D Dd v.1 s)
    (fullSeparatedSlice D Dd hD hDd S hφ s k₀)
    (fun v p y => fullSeparatedSlice_covariant D Dd hD hDd S hφ s k₀ v p y)
    (fun v j hj y => congrArg (fullSeparationEquiv D Dd hD hDd S).symm (hJ v j hj y))
  refine hex.elim fun d hd => ?_
  refine hd.elim fun f hf => ?_
  refine hf.elim fun q hq => ?_
  have hcov := hq.1
  have hinv := hq.2.1
  have hsum := hq.2.2
  choose g hg using fun k (v : S) => exists_sourceSection D Dd v.1 s (f k v)
    (fun p x => hcov k v p x) (J v) (fun j hj x => hinv k v x j hj)
  exact ⟨d, g, q, fun y => (hsum y).trans (Finset.sum_congr rfl fun k _ =>
    congrArg (fun x => PiTensorProduct.tprod ℂ x ⊗ₜ[ℂ] q k)
      (funext fun v => (hg k v (y v)).symm))⟩

open InfinitePlaceFamily Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
open ArchimedeanGL ArchimedeanSection
attribute [local instance] leviCoefficientsAddCommGroup jointFiniteGroup

/-- The joint expansion for an arbitrary section of the pair, retaining the entire
finite restrictions when separating the places of `S`. -/
theorem jointLocalSections_full {π : ∀ i : Index F, Blocks (placeField i) (blockShape r t)}
    (e₀ : ∀ i, (π i (0 : Fin 2)).KFinite ≃ₗ[ℂ] T.placeDensityModels.subspace i)
    (e₁ : ∀ i, (π i (1 : Fin 2)).KFinite ≃ₗ[ℂ] (dualRealization T').placeDensityModels.subspace i)
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    (he₀ : ∀ i, IsBlockModel T.placeDensityModels i (π i (0 : Fin 2)) (e₀ i))
    (he₁ : ∀ i, IsBlockModel (dualRealization T').placeDensityModels i (π i (1 : Fin 2)) (e₁ i))
    (s : ℂ) {h : AdelicGL F N} (hhS : ∀ v ∈ S, comp F N v h = 1)
    (hhinf : AdelicGL.infinite F N h = 1)
    (hD : HasIrreducibleAdmissibleComponents D) (hDd : HasIrreducibleAdmissibleComponents Dd) :
    JointLocalSectionsStatement e₀ e₁ D Dd S φ s h := by
  exact jointLocalSections_of_separation e₀ e₁ D Dd S hφ
    (CuspidalOperatorRealization.FiniteSlice.whole T)
    (CuspidalOperatorRealization.FiniteSlice.whole (dualRealization T'))
    (hasFiniteSliceSpan_whole hφ) he₀ he₁ s hhS hhinf (fullSeparationEquiv D Dd hD hDd S)
    (exists_fullSemilocalSections D Dd hD hDd S hφ s)

end Langlands.Global.GeneralLinearResidual
