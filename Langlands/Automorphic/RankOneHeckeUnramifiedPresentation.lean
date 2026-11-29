import Langlands.Automorphic.RankOneHeckeRealization
import Langlands.Automorphic.LocalComponentCentralCharacter
import Langlands.Automorphic.Unramified.WeakBaseChangeCentralCharacter

/-! # The rank-one presentation at every unramified place of the character -/

noncomputable section

open scoped Classical

namespace Langlands.Automorphic

open Langlands.Global Langlands.Global.FiniteAdelicGL Langlands.Global.AdelicFunctoriality
open Langlands.Unramified Langlands.RestrictedTensor

universe u uV uW

variable {F : Type u} [Field F] [NumberField F]

local instance rankOneRationalAddCommGroup (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance rankOneContinuousAddCommGroup (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance rankOneSmoothAddCommGroup (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance rankOneFormsAddCommGroup (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance rankOneLocalSpaceAddCommGroup {n : ℕ} {v : FinitePlace F}
    (A : LocalRealization F n v) : AddCommGroup A.Space := Submodule.addCommGroup _

private theorem scalar_mem_localIntegral {v : FinitePlace F} (z : (FiniteCompletion F v)ˣ)
    (hz : z ∈ (Submonoid.ofClass (v.adicCompletionIntegers F)).units) :
    GeneralLinear.scalar (n := 1) z ∈ localIntegral F 1 v := by
  rw [mem_localIntegral]
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j
  · exact hz.1
  · rw [← map_inv GeneralLinear.scalar]
    exact hz.2

private theorem det_mem_integralUnits {v : FinitePlace F} (g : FiniteLocalGL F 1 v)
    (hg : g ∈ localIntegral F 1 v) :
    GeneralLinear.determinant g ∈ (Submonoid.ofClass (v.adicCompletionIntegers F)).units := by
  obtain ⟨hmat, hinv⟩ := (mem_localIntegral F 1 v g).mp hg
  refine ⟨?_, ?_⟩
  · change ((g : Matrix (Fin 1) (Fin 1) (FiniteCompletion F v)).det) ∈ v.adicCompletionIntegers F
    rw [Matrix.det_fin_one]
    exact hmat 0 0
  · change ((GeneralLinear.determinant g)⁻¹ : (FiniteCompletion F v)ˣ).val ∈
      v.adicCompletionIntegers F
    rw [← map_inv (GeneralLinear.determinant (n := 1) (R := FiniteCompletion F v))]
    change (((g⁻¹ : FiniteLocalGL F 1 v) : Matrix (Fin 1) (Fin 1) (FiniteCompletion F v)).det) ∈
      v.adicCompletionIntegers F
    rw [Matrix.det_fin_one]
    exact hinv 0 0

variable [CompactSpace (AdeleQuotient F)]

namespace CuspidalSpectralPresentation

/-- A nonexceptional rank-one place has unramified central character. -/
theorem rankOne_isUnramifiedAt_of_hasCentralCharacter {S : CuspidalOperatorRealization F 0}
    (D : CuspidalSpectralPresentation.{u, uV} S) (χ : HeckeCharacter F)
    (hχ : S.HasCentralCharacter χ) (v : FinitePlace F) (hv : v ∉ D.exceptional) :
    χ.IsUnramifiedAt v := by
  intro z hz
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (D.hasSpectrum v hv).1
  change x ∈ fixedVectors (D.localComponent v).representation
    (Correspondence.sphericalSubgroup (CompletionPadic.padicField v) 0) at hx
  rw [← localIntegral_eq_sphericalSubgroup F v 0] at hx
  have hfix := hx ⟨_, scalar_mem_localIntegral z hz⟩
  have hcent := (D.localComponent v).representation_scalar_of_hasCentralCharacter χ
    (D.localComponent_hasCentralCharacter v χ hχ) z x
  apply Units.ext
  exact smul_left_injective ℂ hx0 (hcent.symm.trans (hfix.trans (one_smul ℂ x).symm))

end CuspidalSpectralPresentation

namespace CuspidalSpectralPresentation

variable {r : ℕ} {S : CuspidalOperatorRealization F r}
variable (P : CuspidalSpectralPresentation.{u, uW} S) (U : Finset (FinitePlace F))
variable (hfix : ∀ v ∉ U, ∀ g ∈ localIntegral F (r + 1) v,
  (P.localFactor v).representation g (P.reference v) = P.reference v)

/-- Keep the factors, the reference vectors, and the actual slice while changing the starting
stage of the restricted tensor product. -/
private def tensorPresentationWithExceptions (hnez : ∀ v ∉ U, P.reference v ≠ 0) :
    FiniteTensorPresentation F (r + 1) (fun v => (P.localFactor v).representation)
      U P.reference hfix P.finiteSlice.subspace := by
  let ρ := fun v => (P.localFactor v).representation
  let e := P.reference
  let c : (tensorRepresentation F (r + 1) ρ U e hfix).Equiv
      (tensorRepresentation F (r + 1) ρ P.tensorExceptional e P.reference_fixed) :=
    Representation.Equiv.mk
      (Langlands.RestrictedTensor.congr U P.tensorExceptional e e
        (fun v => LinearEquiv.refl ℂ (P.localFactor v)) (Filter.Eventually.of_forall fun _ => rfl))
      (fun g => (tensorIntertwiner F (r + 1) ρ ρ _ _ e e hfix P.reference_fixed
        (fun v => Representation.IntertwiningMap.id (ρ v))
        (Filter.Eventually.of_forall fun _ => rfl)).isIntertwining' g)
  exact ⟨hnez, c.trans P.presentation.equiv⟩

private def newLocalComponentEquiv (hnez : ∀ v ∉ U, P.reference v ≠ 0) (v : FinitePlace F) :
    (P.localComponent v).representation.Equiv
      ((P.tensorPresentationWithExceptions U hfix hnez).localComponent
        P.finiteSlice.nonzero v).representation :=
  (P.presentation.localComponentEquiv P.finiteSlice.nonzero v).symm.trans
    ((P.tensorPresentationWithExceptions U hfix hnez).localComponentEquiv P.finiteSlice.nonzero v)

omit [CompactSpace (AdeleQuotient F)] in
private theorem hasSpectrum_of_local_equiv {v : FinitePlace F}
    {A B : LocalRealization F (r + 1) v} (e : A.representation.Equiv B.representation)
    (hI : A.IsIrreducible) (hA : A.IsAdmissible) (s : Eigenvalues (r + 1))
    (h : A.HasSphericalHeckeSpectrum s) : B.HasSphericalHeckeSpectrum s := by
  let A' := A.padicObject hI hA
  let B' := B.padicObject ((isIrreducible_iff_of_equiv e).mp hI)
    ((isAdmissible_iff_of_equiv e).mp hA)
  exact (hasSphericalHeckeSpectrum_iff_of_equiv (CompletionPadic.padicField v)
    (A := A') (B := B') e s).mp h

private theorem hasSpectrum_heckeDeterminantTwist (χ : HeckeCharacter F) (v : FinitePlace F)
    (hv : v ∉ P.exceptional)
    (hlocal : ∀ g ∈ localIntegral F (r + 1) v, χ.finiteLocalDeterminant (r + 1) v g = 1) :
    ((P.heckeDeterminantTwist χ).localComponent v).HasSphericalHeckeSpectrum
      (Eigenvalues.scale (χ.finiteUniformizerValue v) (P.spectralSystem.eigenvalues v hv)) := by
  let L := P.localComponent v
  have hI := (P.presentation.localComponent_isIrreducible_iff
    P.finiteSlice.nonzero v).mpr (P.unramified.irreducible v hv)
  have hA := (P.presentation.localComponent_isAdmissible_iff
    P.finiteSlice.nonzero v).mpr (P.unramified.admissible v hv)
  exact hasSpectrum_of_local_equiv (P.heckeDeterminantTwistLocalComponentEquiv χ v).symm
    ((L.heckeDeterminantTwist_isIrreducible_iff χ).mpr hI)
    ((L.heckeDeterminantTwist_isAdmissible_iff χ).mpr hA)
    _ (L.hasSphericalHeckeSpectrum_heckeDeterminantTwist χ hlocal _ (P.hasSpectrum v hv))

private def withExceptions (hnez : ∀ v ∉ U, P.reference v ≠ 0)
    (hIA : ∀ v, (P.localComponent v).IsIrreducible ∧ (P.localComponent v).IsAdmissible)
    (s : ∀ v ∉ U, Eigenvalues (r + 1))
    (h : ∀ v hv, (P.localComponent v).HasSphericalHeckeSpectrum (s v hv)) :
    CuspidalSpectralPresentation.{u, uW} S where
  finiteSlice := P.finiteSlice
  localFactor := P.localFactor
  tensorExceptional := U
  reference := P.reference
  reference_fixed := hfix
  presentation := P.tensorPresentationWithExceptions U hfix hnez
  exceptional := U
  unramified :=
    { exceptional_subset := fun _ hv => hv
      irreducible := fun v _ => (P.presentation.localComponent_isIrreducible_iff
        P.finiteSlice.nonzero v).mp (hIA v).1
      admissible := fun v _ => (P.presentation.localComponent_isAdmissible_iff
        P.finiteSlice.nonzero v).mp (hIA v).2
      eigenvalues := s
      hasSpectrum := fun v hv => hasSpectrum_of_local_equiv
        (P.newLocalComponentEquiv U hfix hnez v) (hIA v).1 (hIA v).2 _ (h v hv) }

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem withExceptions_localComponent_isIrreducible_admissible
    (hnez : ∀ v ∉ U, P.reference v ≠ 0)
    (hIA : ∀ v, (P.localComponent v).IsIrreducible ∧ (P.localComponent v).IsAdmissible)
    (s : ∀ v ∉ U, Eigenvalues (r + 1))
    (h : ∀ v hv, (P.localComponent v).HasSphericalHeckeSpectrum (s v hv)) (v : FinitePlace F) :
    ((P.withExceptions U hfix hnez hIA s h).localComponent v).IsIrreducible ∧
      ((P.withExceptions U hfix hnez hIA s h).localComponent v).IsAdmissible := by
  dsimp only [localComponent, withExceptions]
  let Q := P.tensorPresentationWithExceptions U hfix hnez
  have hI := (P.presentation.localComponent_isIrreducible_iff
    P.finiteSlice.nonzero v).mp (hIA v).1
  have hA := (P.presentation.localComponent_isAdmissible_iff
    P.finiteSlice.nonzero v).mp (hIA v).2
  exact ⟨(Q.localComponent_isIrreducible_iff P.finiteSlice.nonzero v).mpr hI,
    (Q.localComponent_isAdmissible_iff P.finiteSlice.nonzero v).mpr hA⟩

end CuspidalSpectralPresentation

namespace RankOneHecke

/-- The finite set of ramified places of a Hecke character. -/
private def ramifiedPlaces (χ : HeckeCharacter F) : Finset (FinitePlace F) :=
  (HeckeFunctionalEquation.exists_finset_isUnramifiedAt F χ).choose.filter
    fun v => ¬ χ.IsUnramifiedAt v

omit [CompactSpace (AdeleQuotient F)] in
private theorem mem_ramifiedPlaces (χ : HeckeCharacter F) (v : FinitePlace F) :
    v ∈ ramifiedPlaces χ ↔ ¬ χ.IsUnramifiedAt v := by
  unfold ramifiedPlaces
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  by_contra hv
  exact h ((HeckeFunctionalEquation.exists_finset_isUnramifiedAt F χ).choose_spec v hv)

omit [CompactSpace (AdeleQuotient F)] in
private theorem localDeterminant_eq_one_of_isUnramifiedAt (χ : HeckeCharacter F)
    {v : FinitePlace F} (hv : χ.IsUnramifiedAt v) (g : FiniteLocalGL F 1 v)
    (hg : g ∈ localIntegral F 1 v) : χ.finiteLocalDeterminant 1 v g = 1 := by
  rw [HeckeCharacter.finiteLocalDeterminant_eq_finiteComponent_det]
  exact hv _ (det_mem_integralUnits g hg)

private theorem unramifiedReference_fixed (χ : HeckeCharacter F) (v : FinitePlace F)
    (hv : v ∉ ramifiedPlaces χ) (g : FiniteLocalGL F 1 v) (hg : g ∈ localIntegral F 1 v) :
    ((presentation.{u, uW} χ).localFactor v).representation g
      ((presentation.{u, uW} χ).reference v) = (presentation.{u, uW} χ).reference v := by
  have hu : χ.IsUnramifiedAt v := not_not.mp (fun h => hv ((mem_ramifiedPlaces χ v).2 h))
  change (χ.finiteLocalDeterminant 1 v g : ℂ) •
    ((ConstantFunctions.rankOneSpectralPresentation.{u, uW} F).localFactor v).representation g
      ((ConstantFunctions.rankOneSpectralPresentation.{u, uW} F).reference v) = _
  rw [localDeterminant_eq_one_of_isUnramifiedAt χ hu g hg, Units.val_one, one_smul]
  exact (ConstantFunctions.rankOneSpectralPresentation.{u, uW} F).reference_fixed v
    (by change v ∉ (∅ : Finset _); simp) g hg

private theorem reference_ne_zero (χ : HeckeCharacter F) (v : FinitePlace F) :
    (presentation.{u, uW} χ).reference v ≠ 0 := by
  change (ULift.up (1 : ℂ) : ULift ℂ) ≠ 0
  exact fun h => one_ne_zero (congrArg ULift.down h)

private theorem localComponent_isIrreducible_admissible (χ : HeckeCharacter F) (v : FinitePlace F) :
    ((presentation.{u, uW} χ).localComponent v).IsIrreducible ∧
      ((presentation.{u, uW} χ).localComponent v).IsAdmissible := by
  have h := presentation_localComponent_isSupercuspidal.{u, uW} χ v
  exact ⟨h.1, h.2.1⟩

private theorem presentation_hasSpectrum_of_isUnramifiedAt (χ : HeckeCharacter F)
    (v : FinitePlace F) (hv : χ.IsUnramifiedAt v) :
    ((presentation.{u, uW} χ).localComponent v).HasSphericalHeckeSpectrum
      (Eigenvalues.scale (χ.finiteUniformizerValue v) rankOneTrivialSpectrum) := by
  let P₀ := ConstantFunctions.rankOneSpectralPresentation.{u, uW} F
  have hv₀ : v ∉ P₀.exceptional := by change v ∉ (∅ : Finset _); simp
  exact P₀.hasSpectrum_heckeDeterminantTwist χ v hv₀
    (localDeterminant_eq_one_of_isUnramifiedAt χ hv)

/-- The rank-one twist of the constant presentation with exceptions exactly the ramified places. -/
def unramifiedPresentation (χ : HeckeCharacter F) :
    CuspidalSpectralPresentation.{u, uW} (cuspidal χ) :=
  (presentation.{u, uW} χ).withExceptions (ramifiedPlaces χ) (unramifiedReference_fixed χ)
    (fun v _ => reference_ne_zero χ v) (localComponent_isIrreducible_admissible χ)
    (fun v _ => Eigenvalues.scale (χ.finiteUniformizerValue v) rankOneTrivialSpectrum)
    (fun v hv => presentation_hasSpectrum_of_isUnramifiedAt χ v
      (not_not.mp fun h => hv ((mem_ramifiedPlaces χ v).2 h)))

@[simp] theorem not_exceptional_unramifiedPresentation (χ : HeckeCharacter F) (v : FinitePlace F) :
    v ∉ (unramifiedPresentation.{u, uW} χ).spectralSystem.exceptional ↔ χ.IsUnramifiedAt v := by
  change v ∉ ramifiedPlaces χ ↔ _
  rw [mem_ramifiedPlaces, not_not]

@[simp] theorem eigenvalues_unramifiedPresentation (χ : HeckeCharacter F) (v : FinitePlace F)
    (hv : v ∉ (unramifiedPresentation.{u, uW} χ).spectralSystem.exceptional) :
    (unramifiedPresentation.{u, uW} χ).spectralSystem.eigenvalues v hv =
      Eigenvalues.scale (χ.finiteUniformizerValue v) rankOneTrivialSpectrum := rfl

set_option maxHeartbeats 1000000 in
theorem unramifiedPresentation_localComponent_isIrreducible_admissible (χ : HeckeCharacter F)
    (v : FinitePlace F) : ((unramifiedPresentation.{u, uW} χ).localComponent v).IsIrreducible ∧
      ((unramifiedPresentation.{u, uW} χ).localComponent v).IsAdmissible :=
  (presentation.{u, uW} χ).withExceptions_localComponent_isIrreducible_admissible
    (ramifiedPlaces χ) (unramifiedReference_fixed χ) (fun v _ => reference_ne_zero χ v)
    (localComponent_isIrreducible_admissible χ) _ _ v

theorem cuspidal_hasCentralCharacter (χ : HeckeCharacter F) :
    (cuspidal χ).HasCentralCharacter χ := by
  let S := (ConstantFunctions.rankOneCuspidal F).realization
  change (S.heckeDeterminantTwist χ).toFiniteRealization.HasCentralCharacter χ
  rw [OperatorRealization.toFiniteRealization_heckeDeterminantTwist]
  have h := (ConstantFunctions.rankOneCuspidal F).realization.toFiniteRealization
    |>.heckeDeterminantTwist_hasCentralCharacter χ (1 : HeckeCharacter F)
      (ConstantFunctions.rankOneCuspidal_hasCentralCharacter F)
  have hχ : χ * (1 : HeckeCharacter F) = χ :=
    DFunLike.ext _ _ fun a => by
      change χ a * 1 = χ a
      exact mul_one _
  simpa only [Nat.zero_add, pow_one, hχ] using h

section NormComp

open scoped NumberField

variable {E : Type u} [Field E] [NumberField E] [Algebra F E]
  [CompactSpace (AdeleQuotient E)]

private theorem rankOne_eigenvalues_eq (S : CuspidalOperatorRealization F 0)
    (D : CuspidalSpectralPresentation.{u, uV} S) (χ : HeckeCharacter F)
    (hχ : S.HasCentralCharacter χ) (v : FinitePlace F)
    (hv : v ∉ D.spectralSystem.exceptional) :
    D.spectralSystem.eigenvalues v hv =
      Eigenvalues.ofTuple (fun _ => χ.finiteUniformizerValue v) := by
  let s := D.spectralSystem.eigenvalues v hv
  obtain ⟨z, hz⟩ := Eigenvalues.ofTuple_surjective 1 s
  have ht := CuspidalOperatorRealization.finiteUniformizerValue_eq_elementaryCoefficient v hχ D hv
  change (χ.finiteUniformizerValue v : ℂ) = elementaryCoefficient s 1 at ht
  rw [← hz, elementaryCoefficient_rank] at ht
  have heq : χ.finiteUniformizerValue v = z 0 := Units.ext (by
    simpa [Eigenvalues.ofTuple, List.ofFn_succ] using ht)
  change s = _
  rw [← hz]
  congr 1
  funext i
  exact (congrArg z (Subsingleton.elim i 0)).trans heq.symm

/-- The rank-one norm pullback has the residue-degree Satake spectrum at every place
where the lower presentation is defined and the extension is unramified. -/
theorem unramifiedPresentation_normComp_satake
    {S : CuspidalOperatorRealization F 0} (D : CuspidalSpectralPresentation.{u, uV} S)
    (χ : HeckeCharacter F) (hχ : S.HasCentralCharacter χ)
    (v : FinitePlace F) (hv : v ∉ D.spectralSystem.exceptional)
    (he : ∀ w : FinitePlacesAbove E v, w.1.asIdeal.ramificationIdx (𝓞 F) = 1) :
    ∃ hw : ∀ w : FinitePlacesAbove E v, w.1 ∉
        (unramifiedPresentation.{u, uW} (χ.normComp (L := E))).spectralSystem.exceptional,
      ∀ w : FinitePlacesAbove E v,
        (unramifiedPresentation.{u, uW} (χ.normComp (L := E))).spectralSystem.eigenvalues w.1 (hw w) =
          (D.spectralSystem.eigenvalues v hv).power (w.1.asIdeal.inertiaDeg (𝓞 F)) := by
  have hc := D.rankOne_isUnramifiedAt_of_hasCentralCharacter χ hχ v hv
  refine ⟨fun w => (not_exceptional_unramifiedPresentation _ w.1).mpr
    (χ.normComp_isUnramifiedAt v hc w), fun w => ?_⟩
  rw [eigenvalues_unramifiedPresentation, χ.normComp_finiteUniformizerValue v w (he w) hc,
    rankOne_eigenvalues_eq S D χ hχ v hv]
  simp [rankOneTrivialSpectrum]

/-- The rank-one norm pullback is an arithmetic weak base change of the lower
presentation. -/
theorem unramifiedPresentation_normComp_isArithmeticWeakBaseChangeOf
    {S : CuspidalOperatorRealization F 0} (D : CuspidalSpectralPresentation.{u, uV} S)
    (χ : HeckeCharacter F) (hχ : S.HasCentralCharacter χ) :
    (unramifiedPresentation.{u, uW} (χ.normComp (L := E))).spectralSystem
      |>.IsArithmeticWeakBaseChangeOf D.spectralSystem := by
  filter_upwards [D.spectralSystem.exceptional.eventually_cofinite_notMem,
    eventually_ramificationIdx_eq_one (K := F) (L := E)] with v hv he
  have he' (w : FinitePlacesAbove E v) : w.1.asIdeal.ramificationIdx (𝓞 F) = 1 := he w.1 w.2
  obtain ⟨hw, hpow⟩ := unramifiedPresentation_normComp_satake.{u, uV, uW} D χ hχ v hv he'
  exact ⟨hv, hw, he', hpow⟩

end NormComp
end RankOneHecke
end Langlands.Automorphic
