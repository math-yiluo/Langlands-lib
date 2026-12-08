import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzLevelFiniteRealization
import Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction

/-! # Smooth lifts of the spectral projections of automorphic forms -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open NumberField MeasureTheory Set
open Langlands.Archimedean Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical TensorProduct

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem finite_image_of_intertwines {M X Y W : Type*} [Monoid M]
    [AddCommMonoid X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ M X) (ρY : Representation ℂ M Y) (ρW : Representation ℂ M W)
    (i : X →ₗ[ℂ] Y) (j : X →ₗ[ℂ] W) (hi : Function.Injective i)
    (hY : ∀ m x, i (ρ m x) = ρY m (i x))
    (hW : ∀ m x, j (ρ m x) = ρW m (j x))
    (x : X) (h : FiniteVectors.IsFiniteVector ρY (i x)) :
    FiniteVectors.IsFiniteVector ρW (j x) := by
  let R := FiniteVectors.orbitSpan ρY (i x)
  let e := LinearEquiv.ofInjective i hi
  have hr : R ≤ i.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    exact ⟨ρ m x, hY m x⟩
  let B : R →ₗ[ℂ] W := j.comp (e.symm.toLinearMap.comp (Submodule.inclusion hr))
  let : Module.Finite ℂ R := h
  have hspan : FiniteVectors.orbitSpan ρW (j x) ≤ B.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    let v : R := ⟨ρY m (i x), FiniteVectors.action_mem_orbitSpan ρY m (i x)⟩
    have hv : Submodule.inclusion hr v = e (ρ m x) := Subtype.ext (hY m x).symm
    refine ⟨v, ?_⟩
    change j (e.symm (Submodule.inclusion hr v)) = ρW m (j x)
    rw [hv, e.symm_apply_apply, hW]
  exact Module.Finite.of_injective (Submodule.inclusion hspan) (Submodule.inclusion_injective hspan)

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  (χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ)
  (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution))
  (hJ : IsCompact (J : Set (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)))

local notation "σ" => D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "H" => QuotientPoints D.rationalInvolution
local notation "Λ" => rationalSubgroup D.rationalInvolution
local notation "Q" => LeftQuotient (rationalSubgroup D.rationalInvolution)
local notation "z" => D.positiveRealScalarStabilizer C
local notation "χ₊" => D.kottwitzPositiveScalarCharacter χ
local notation "Auto" => D.automorphicCharacterForms C z χ₊
local notation "Forms" => D.rationalCharacterFunctions C z χ₊
local notation "πf" => D.rationalCharacterFiniteAction C z χ₊
local notation "πa" => D.automorphicCharacterFiniteAction C z χ₊
local notation "Level" => Langlands.fixedVectors (R := ℂ) (V := Forms) πf J.toSubgroup
local notation "AutoLevel" => Langlands.fixedVectors (R := ℂ) (V := Auto) πa J.toSubgroup
local notation "ha" => D.positiveRealScalarStabilizer_ad C
local notation "hz" => D.positiveRealScalarStabilizer_commute C
local notation "κa" => D.automorphicCharacterLevelKAction C z χ₊ hz J.toSubgroup
local notation "δa" => D.automorphicCharacterLevelLieAction C z χ₊ ha J.toSubgroup

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

/-- Inclusion of the finite-level automorphic forms of fixed character into the
smooth functions of that character at the same finite level. -/
def automorphicLevelToSmoothLevel : AutoLevel →ₗ[ℂ] Level :=
  let T := D.automorphicToRationalCharacter C z χ₊
  (T.comp (AutoLevel).subtype).codRestrict Level fun φ k => by
    change πf k.val (T φ.val) = T φ.val
    have h := (D.automorphicToRationalCharacter_finiteAction C z χ₊ k.val φ.val).symm
    have hf : πa k.val φ.val = φ.val := φ.prop k
    exact h.trans (congrArg T hf)

local notation "toSmooth" => automorphicLevelToSmoothLevel D C χ J

variable [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution))) [IsFiniteMeasure ν]

local notation "V" => Lp ℂ 2 ν
local notation "hilbertLift" => smoothLevelL2 D C χ J hJ ν

theorem smoothLevelL2_automorphicLevelToSmoothLevel (φ : AutoLevel) :
    hilbertLift (toSmooth φ) = D.kottwitzAutomorphicL2 C χ ν φ.val := by
  apply Lp.ext
  filter_upwards [smoothLevelL2_coeFn D C χ J hJ ν (toSmooth φ),
    D.kottwitzAutomorphicL2_coeFn C χ ν φ.val] with q h1 h2
  have he : smoothCharacterQuotient D C χ (toSmooth φ).val q =
      D.kottwitzAutomorphicQuotient C χ φ.val q := by
    induction q using Quotient.inductionOn with
    | h a => rfl
  exact h1.trans (he.trans h2.symm)

variable (μH : Measure (QuotientPoints D.rationalInvolution))
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)

local notation "Kact" => D.kottwitzQuotientCompactRepresentation C χ ν hν.right_invariant

theorem isFiniteVector_kottwitzAutomorphicL2 (φ : Auto) :
    FiniteVectors.IsFiniteVector Kact (D.kottwitzAutomorphicL2 C χ ν φ) := by
  let t : Auto →ₗ[ℂ] D.smoothFunctions :=
    (D.automorphicToSmooth C).comp (D.automorphicCharacterForms C z χ₊).subtype
  let ρ := D.automorphicCharacterKAction C z χ₊ hz
  let B := D.kottwitzAutomorphicL2 C χ ν
  obtain ⟨⟨⟨_, _⟩, hK⟩, _⟩ := D.automorphicToSmooth_mem C φ.val
  exact finite_image_of_intertwines ρ (D.archimedeanTranslation C) Kact t B
    (fun _ _ h => Subtype.ext (D.automorphicToSmooth_injective C h))
    (fun _ _ => rfl) (Representation.IntertwiningMap.isIntertwining ρ Kact
      (D.kottwitzAutomorphicL2CompactIntertwiner C χ ν hν.right_invariant)) φ hK

variable [T2Space (QuotientPoints D.rationalInvolution)]
  [DiscreteTopology (rationalSubgroup D.rationalInvolution)]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [ν.IsOpenPosMeasure]
  (S : QuotientSpectrum D.rationalInvolution μH ν hν) (P : S.summands)

local notation "γ" => multiplierOneMatrixAction D C (quotientLevelSummandRealAction σ μH ν hν S P J)

private local instance : CompleteSpace P.val := (S.closed P).completeSpace_coe

local notation "prP" => P.val.starProjection

variable (hχ : Continuous χ)
  (hsm : HasMultiplierOneSmoothImages D C
    (multiplierOneMatrixAction D C (quotientLevelSummandRealAction D.rationalInvolution μH ν hν S P J)))

/-- The smooth level lift of the Hilbert projection of an automorphic form. -/
def automorphicProjectionToSmoothLevel : AutoLevel →ₗ[ℂ] Level := by
  let e := LinearEquiv.ofInjective hilbertLift (smoothLevelL2_injective D C χ J hJ ν)
  let T : AutoLevel →ₗ[ℂ] V := (prP).toLinearMap.comp ((hilbertLift).comp toSmooth)
  have hT (φ : AutoLevel) : T φ ∈ LinearMap.range hilbertLift := by
    have hfinite := isFiniteVector_kottwitzAutomorphicL2 D C χ ν μH hν φ.val
    rw [← smoothLevelL2_automorphicLevelToSmoothLevel D C χ J hJ ν φ] at hfinite
    exact exists_smoothLevel_projection D C χ μH ν hν S P J hJ hχ hsm (toSmooth φ) hfinite
  exact e.symm.toLinearMap.comp (T.codRestrict _ hT)

local notation "liftP" => automorphicProjectionToSmoothLevel D C χ J hJ ν μH hν S P hχ hsm

theorem smoothLevelL2_automorphicProjectionToSmoothLevel (φ : AutoLevel) :
    hilbertLift (liftP φ) = prP (hilbertLift (toSmooth φ)) := by
  unfold automorphicProjectionToSmoothLevel
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact congrArg (fun v : LinearMap.range hilbertLift => v.val)
    ((LinearEquiv.ofInjective hilbertLift (smoothLevelL2_injective D C χ J hJ ν)).apply_symm_apply _)

theorem automorphicProjectionToSmoothLevel_compact (k : D.archimedeanCentralizer C) (φ : AutoLevel) :
    liftP (κa k φ) = smoothLevelCompactAction D C χ J k (liftP φ) := by
  apply smoothLevelL2_injective D C χ J hJ ν
  rw [smoothLevelL2_automorphicProjectionToSmoothLevel, smoothLevelL2_compact D C χ J hJ ν hν.right_invariant]
  have hs : toSmooth (κa k φ) = smoothLevelCompactAction D C χ J k (toSmooth φ) := by rfl
  rw [hs, smoothLevelL2_compact D C χ J hJ ν hν.right_invariant,
    smoothLevelL2_automorphicProjectionToSmoothLevel]
  exact quotientSummand_starProjection_compact D C χ μH ν hν S P k _

theorem automorphicProjectionToSmoothLevel_realLie (X : D.realLieAlgebra) (φ : AutoLevel) :
    liftP (δa ((1 : ℂ) ⊗ₜ[ℝ] X) φ) = smoothLevelLieAction D C χ J ((1 : ℂ) ⊗ₜ[ℝ] X) (liftP φ) := by
  apply smoothLevelL2_injective D C χ J hJ ν
  rw [smoothLevelL2_automorphicProjectionToSmoothLevel]
  have hs : toSmooth (δa ((1 : ℂ) ⊗ₜ[ℝ] X) φ) =
      smoothLevelLieAction D C χ J ((1 : ℂ) ⊗ₜ[ℝ] X) (toSmooth φ) := by rfl
  rw [hs]
  exact (smoothLevelL2_projection_lie D C χ μH ν hν S P J hJ hχ
    (toSmooth φ) (liftP φ) (smoothLevelL2_automorphicProjectionToSmoothLevel
      D C χ J hJ ν μH hν S P hχ hsm φ) X).symm

/-- Forget scalar covariance, rational invariance, and the finite-level condition
of a smooth level function. -/
def smoothFunctionOfLevel : Level →ₗ[ℂ] D.smoothFunctions :=
  (D.rationalToSmooth).comp ((D.rationalCharacterFunctions C z χ₊).subtype.comp (Level).subtype)

local notation "fromLevel" => smoothFunctionOfLevel D C χ J
local notation "sourceSmooth" => (fromLevel).comp toSmooth
local notation "projectedSmooth" => (fromLevel).comp liftP

private theorem projectedSmooth_lie (X : D.complexLieAlgebra) (φ : AutoLevel) :
    projectedSmooth (δa X φ) = D.smoothLie C X (projectedSmooth φ) := by
  have hr (Y : D.realLieAlgebra) :
      projectedSmooth (δa ((1 : ℂ) ⊗ₜ[ℝ] Y) φ) =
        D.smoothLie C ((1 : ℂ) ⊗ₜ[ℝ] Y) (projectedSmooth φ) :=
    congrArg fromLevel (automorphicProjectionToSmoothLevel_realLie D C χ J hJ ν μH hν S P hχ hsm Y φ)
  induction X using TensorProduct.inductionOn with
  | tmul c Y =>
    have hc : c ⊗ₜ[ℝ] Y = c • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hr]
  | add X Y hX hY =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hX, hY]

local notation "centerLevel" =>
  ((envelopingAction δa).comp (Subalgebra.center ℂ D.EnvelopingAlgebra).val).toMonoidHom

omit [Module.Finite ℚ A] [CompactSpace Q] [T2Space H] [DiscreteTopology Λ]
  [SecondCountableTopology Gf] [LocallyCompactSpace Gf] in
private theorem sourceSmooth_injective : Function.Injective sourceSmooth := by
  intro φ ψ h
  apply Subtype.ext
  apply Subtype.ext
  exact D.automorphicToSmooth_injective C h

/-- Compact finiteness of an automorphic form passes to its projected smooth lift. -/
theorem automorphicProjection_compactFinite (φ : AutoLevel) :
    FiniteVectors.IsFiniteVector (D.archimedeanTranslation C) (projectedSmooth φ) := by
  obtain ⟨⟨⟨_, _⟩, hK⟩, _⟩ := D.automorphicToSmooth_mem C φ.val.val
  exact finite_image_of_intertwines κa (D.archimedeanTranslation C) (D.archimedeanTranslation C)
    sourceSmooth projectedSmooth (sourceSmooth_injective D C χ J) (fun _ _ => rfl)
    (fun k a => congrArg fromLevel
      (automorphicProjectionToSmoothLevel_compact D C χ J hJ ν μH hν S P hχ hsm k a)) φ hK

private local instance : AddCommGroup AutoLevel :=
  @Submodule.addCommGroup ℂ Auto _ _ _ (AutoLevel)

private local instance : Module ℂ AutoLevel :=
  @Submodule.module ℂ Auto _ _ _ (AutoLevel)

omit [Module.Finite ℚ A] [CompactSpace Q] [T2Space H] [DiscreteTopology Λ]
  [SecondCountableTopology Gf] [LocallyCompactSpace Gf] in
private theorem sourceSmooth_lie (X : D.complexLieAlgebra) (φ : AutoLevel) :
    sourceSmooth (δa X φ) = D.smoothLie C X (sourceSmooth φ) :=
  D.automorphicToSmooth_automorphicLie C X φ.val.val

omit [Module.Finite ℚ A] [CompactSpace Q] [T2Space H] [DiscreteTopology Λ]
  [SecondCountableTopology Gf] [LocallyCompactSpace Gf] in
private theorem sourceSmooth_enveloping (u : D.EnvelopingAlgebra) (a : AutoLevel) :
    sourceSmooth (envelopingAction δa u a) = D.envelopingAction C u (sourceSmooth a) :=
  envelopingAction_intertwine δa (D.smoothLie C) sourceSmooth (sourceSmooth_lie D C χ J) u a

private theorem projectedSmooth_enveloping (u : D.EnvelopingAlgebra) (a : AutoLevel) :
    projectedSmooth (envelopingAction δa u a) = D.envelopingAction C u (projectedSmooth a) :=
  envelopingAction_intertwine δa (D.smoothLie C) projectedSmooth
    (projectedSmooth_lie D C χ J hJ ν μH hν S P hχ hsm) u a

/-- The centre orbit of a projected smooth lift is the linear image of the
finite-dimensional centre orbit of the original automorphic form. -/
theorem automorphicProjection_centerFinite (φ : AutoLevel) :
    D.IsCenterFinite C (projectedSmooth φ) := by
  obtain ⟨_, hZ⟩ := D.automorphicToSmooth_mem C φ.val.val
  exact finite_image_of_intertwines centerLevel (D.centerAction C).toMonoidHom
    (D.centerAction C).toMonoidHom sourceSmooth projectedSmooth (sourceSmooth_injective D C χ J)
    (fun u => sourceSmooth_enveloping D C χ J u.val)
    (fun u => projectedSmooth_enveloping D C χ J hJ ν μH hν S P hχ hsm u.val) φ hZ

/-- Orthogonal projection to the adelic summand preserves automorphic forms. -/
theorem automorphicProjection_mem_automorphicForms (φ : AutoLevel) :
    (projectedSmooth φ).val ∈ D.automorphicForms C := by
  let ψ := liftP φ
  have hψ := (D.mem_rationalSmoothFunctions_iff ψ.1.1.1).mp ψ.1.1.prop
  refine (D.mem_automorphicForms_iff C _).mpr ⟨(projectedSmooth φ).prop, hψ.2,
    ⟨⟨J, hJ⟩, fun k hk a => smoothLevel_fixed D C χ J ψ ⟨k, hk⟩ a⟩, ?_, ?_⟩
  · exact automorphicProjection_compactFinite D C χ J hJ ν μH hν S P hχ hsm φ
  · exact automorphicProjection_centerFinite D C χ J hJ ν μH hν S P hχ hsm φ

private theorem projectedSmooth_mem_range (φ : AutoLevel) :
    liftP φ ∈ (toSmooth).range := by
  let ψ := liftP φ
  let f : D.automorphicForms C := ⟨ψ.1.1.1,
    automorphicProjection_mem_automorphicForms D C χ J hJ ν μH hν S P hχ hsm φ⟩
  let F : Auto := ⟨f, fun r => by
    apply Subtype.ext
    funext a
    change (D.realTranslation (scalarPoint σ r.val) (D.automorphicToSmooth C f)).val a =
      (χ₊ r : ℂ) * f.val a
    rw [D.realTranslation_apply_coe]
    exact smoothCharacter_scalar D C χ ψ.val r a⟩
  let FJ : AutoLevel := ⟨F, fun k => by
    apply Subtype.ext
    apply Subtype.ext
    funext a
    change (D.finiteTranslation k.val (D.automorphicToSmooth C f)).val a = f.val a
    rw [D.finiteTranslation_apply_coe]
    exact smoothLevel_fixed D C χ J ψ ⟨k.val, k.prop⟩ a⟩
  exact ⟨FJ, rfl⟩

omit [Module.Finite ℚ A] [CompactSpace Q] [T2Space H] [DiscreteTopology Λ]
  [SecondCountableTopology Gf] [LocallyCompactSpace Gf] in
private theorem toSmooth_injective : Function.Injective toSmooth :=
  fun _ _ h => sourceSmooth_injective D C χ J (congrArg fromLevel h)

/-- Orthogonal spectral projection on the space of automorphic forms at a finite level. -/
def automorphicLevelProjection : AutoLevel →ₗ[ℂ] AutoLevel :=
  let e := LinearEquiv.ofInjective toSmooth (toSmooth_injective D C χ J)
  e.symm.toLinearMap.comp ((liftP).codRestrict _ (projectedSmooth_mem_range D C χ J hJ ν μH hν S P hχ hsm))

local notation "projA" => automorphicLevelProjection D C χ J hJ ν μH hν S P hχ hsm

theorem automorphicLevelToSmoothLevel_projection (φ : AutoLevel) :
    toSmooth (projA φ) = liftP φ := by
  unfold automorphicLevelProjection
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact congrArg (fun v : LinearMap.range toSmooth => v.val)
    ((LinearEquiv.ofInjective toSmooth (toSmooth_injective D C χ J)).apply_symm_apply _)

theorem kottwitzAutomorphicL2_projection (φ : AutoLevel) :
    D.kottwitzAutomorphicL2 C χ ν (projA φ).val = prP (D.kottwitzAutomorphicL2 C χ ν φ.val) := by
  rw [← smoothLevelL2_automorphicLevelToSmoothLevel D C χ J hJ ν (projA φ),
    automorphicLevelToSmoothLevel_projection, smoothLevelL2_automorphicProjectionToSmoothLevel,
    smoothLevelL2_automorphicLevelToSmoothLevel]

theorem automorphicLevelProjection_compact (k : D.archimedeanCentralizer C) (φ : AutoLevel) :
    projA (κa k φ) = κa k (projA φ) := by
  apply toSmooth_injective D C χ J
  rw [automorphicLevelToSmoothLevel_projection, automorphicProjectionToSmoothLevel_compact]
  change smoothLevelCompactAction D C χ J k (liftP φ) =
    smoothLevelCompactAction D C χ J k (toSmooth (projA φ))
  rw [automorphicLevelToSmoothLevel_projection]

theorem automorphicLevelProjection_lie (X : D.complexLieAlgebra) (φ : AutoLevel) :
    projA (δa X φ) = δa X (projA φ) := by
  apply sourceSmooth_injective D C χ J
  have hproj (ψ : AutoLevel) : sourceSmooth (projA ψ) = projectedSmooth ψ :=
    congrArg fromLevel (automorphicLevelToSmoothLevel_projection D C χ J hJ ν μH hν S P hχ hsm ψ)
  rw [hproj, projectedSmooth_lie, sourceSmooth_lie, hproj]

end Langlands.Shimura.KottwitzGlobal
