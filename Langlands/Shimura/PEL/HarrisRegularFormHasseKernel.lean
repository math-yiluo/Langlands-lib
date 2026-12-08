import Langlands.GroupScheme.Rational.NumberFieldFiniteGaloisRepresentative
import Langlands.GroupScheme.Rational.NumberFieldHasseKernel
import Langlands.Shimura.PEL.HarrisDomainMultiplierSign
import Langlands.Shimura.PEL.HarrisSimilitudeFiniteGram
import Langlands.Shimura.Unitary.GroupSchemeSmoothProof
import Langlands.Shimura.Unitary.SimilitudeGramAffineSplitting

/-! # Harris form classes and the rational Hasse kernel -/

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open NumberField Langlands.Global Langlands.GroupScheme Langlands.Shimura.PEL
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.AlgebraInvolution.SchemeModel
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "σ" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "b" => D.rationalBasis
local notation "Af" => FiniteAdeles ℚ
local notation "Ω" => AlgebraicClosure ℚ
local notation "U" => GaloisCocycle.cover ℚ Ω
local notation "forms" => LocallyStandardRegularForm (σ)
local notation "gram(" m ")" => gramUnitPoint (b) m

private abbrev HasGramFactor {A : Type} [Ring A] [Algebra ℚ A] (τ : AlgebraInvolution ℚ A)
    (m : Aˣ) (K : Type) [CommRing K] [Algebra ℚ K] : Prop :=
  ∃ (x : (K ⊗[ℚ] A)ˣ) (c : Kˣ), (1 : K) ⊗ₜ[ℚ] (m : A) =
    (x : K ⊗[ℚ] A) * (τ.baseChange K) x * algebraMap K (K ⊗[ℚ] A) (c : K)

private theorem HasGramFactor.map {A K M : Type} [Ring A] [Algebra ℚ A]
    [CommRing K] [Algebra ℚ K] [CommRing M] [Algebra ℚ M]
    {τ : AlgebraInvolution ℚ A} {m : Aˣ} (f : K →ₐ[ℚ] M) (h : HasGramFactor τ m K) :
    HasGramFactor τ m M := by
  obtain ⟨x, c, h⟩ := h
  refine ⟨Units.map (changeCoefficients f).toMonoidHom x, Units.map f.toMonoidHom c, ?_⟩
  change (1 : M) ⊗ₜ[ℚ] (m : A) = changeCoefficients f x.val *
    (τ.baseChange M) (changeCoefficients f x.val) * algebraMap M (M ⊗[ℚ] A) (f c.val)
  simpa only [changeCoefficients_tmul, _root_.map_mul, _root_.map_one,
    changeCoefficients_involution, changeCoefficients_scalar] using congrArg (changeCoefficients f) h

private theorem finite_completion_baseMap (v : Global.FinitePlace ℚ) :
    algebraBaseMap ℚ (placeCompletion ℚ (.inr v)) = Spec.algebraMap ℚ (FiniteCompletion ℚ v) := by
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact Subsingleton.elim _ _

private theorem real_completion_baseMap :
    algebraBaseMap ℚ (placeCompletion ℚ (.inl Rat.infinitePlace)) =
      Spec.algebraMap ℚ Rat.infinitePlace.Completion := by
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact Subsingleton.elim _ _

omit [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem localGramFactor (s : forms) (v : Place ℚ) :
    HasGramFactor (σ) s.unit (placeCompletion ℚ v) := by
  rcases v with v | v
  · have hv : v = Rat.infinitePlace := Subsingleton.elim _ _
    subst v
    change HasGramFactor (σ) s.unit Rat.infinitePlace.Completion
    obtain ⟨x, hx⟩ := s.real_factor
    apply HasGramFactor.map AdelicWeilRestriction.realRatCompletion.toAlgHom
    exact ⟨x, 1, by simpa only [Units.val_one, _root_.map_one, mul_one] using hx⟩
  · obtain ⟨c, x, hx⟩ := s.finite_factor
    let ev : Af →+* placeCompletion ℚ (.inr v) :=
      @AlgHom.toRingHom _ _ _ _ _ _ _ _ (AlgebraInvolution.finiteEvaluation v)
    let f : Af →ₐ[ℚ] placeCompletion ℚ (.inr v) :=
      { toRingHom := ev
        commutes' := fun r => DFunLike.congr_fun (Subsingleton.elim (ev.comp (algebraMap ℚ Af))
          (algebraMap ℚ (placeCompletion ℚ (.inr v)))) r }
    apply HasGramFactor.map f
    refine ⟨x, c, hx.trans ?_⟩
    rw [mul_assoc, Algebra.commutes (c : Af) ((x : Af ⊗[ℚ] A) * (σ).baseChange Af x)]

private def splittingOfForm (s : forms) : GramSplitting (b) (σ) (gram(s.unit)) U := by
  let x := s.real_factor.choose
  have hx := s.real_factor.choose_spec
  let t := gramSplittingOfTensorGram (b) (σ) (CommAlgCat.of ℚ ℝ)
    s.unit x⁻¹ 1 (by rw [inv_inv, _root_.map_one, mul_one]; exact hx)
  exact Classical.choice (gramSplitting_algebraicClosure (b) (σ) _ t)

omit [IsScalarTower E F A] in
private theorem splittingOfForm_locallyTrivial (s : forms) :
    (D.splittingOfForm s).cocycle.LocallyTrivial := by
  intro v
  obtain ⟨x, c, hx⟩ := D.localGramFactor s v
  obtain ⟨t⟩ := gramSplitting_of_gram_factor (b) (σ) (placeCompletion ℚ v) s.unit x c hx
  exact (D.splittingOfForm s).isTrivial_baseChangePullback _ t

private def formHasseClass (s : forms) : NumberFieldHasseKernel ℚ G :=
  NumberFieldHasseKernel.mk (D.splittingOfForm s).cocycle
    (D.splittingOfForm_locallyTrivial s)

private theorem classOf_eq_of_transform {Φ : (E →+* ℝ) → (F →+* ℂ)}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) (s t : forms)
    (h : ∃ q : Aˣ × ℚˣ, (σ).gramTransform q s.unit = t.unit) :
    LocallyStandardRegularForm.classOf (σ) s = LocallyStandardRegularForm.classOf (σ) t := by
  classical
  rcases Nat.even_or_odd n with hn | hn
  · let : IsScalarTower ℚ E F :=
      IsScalarTower.of_algebraMap_eq fun r => ((algebraMap E F).map_rat_algebraMap r).symm
    let := harrisFormClasses_subsingleton_of_even D hn
    exact Subsingleton.elim _ _
  obtain ⟨⟨g, c⟩, h⟩ := h
  rw [gramTransform_eq] at h
  have hr : g * s.unit * (σ).units g = t.unit * scalarUnits c :=
    mul_inv_eq_iff_eq_mul.mp h
  obtain ⟨x, hx⟩ := s.real_factor
  obtain ⟨y, hy⟩ := t.real_factor
  let r : Aˣ →* (ℝ ⊗[ℚ] A)ˣ :=
    Units.map (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] ℝ ⊗[ℚ] A).toMonoidHom
  let μ : ℝˣ := Units.map (algebraMap ℚ ℝ).toMonoidHom c
  let ρ := (σ).baseChange ℝ
  have hs : r s.unit = x * ρ.units x := Units.ext hx
  have ht : r t.unit = y * ρ.units y := Units.ext hy
  have hg : r ((σ).units g) = ρ.units (r g) := Units.ext ((σ).baseChange_tmul ℝ 1 g.val).symm
  have hc : r (scalarUnits c) = scalarUnits μ := by
    apply Units.ext
    change (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] ℝ ⊗[ℚ] A) (algebraMap ℚ A (c : ℚ)) =
      algebraMap ℝ (ℝ ⊗[ℚ] A) (algebraMap ℚ ℝ (c : ℚ))
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ ℝ]
  have hh : r g * (x * ρ.units x) * ρ.units (r g) =
      (y * ρ.units y) * scalarUnits μ := by
    simpa only [_root_.map_mul, hs, ht, hg, hc] using congrArg r hr
  let z := y⁻¹ * r g * x
  have hz : z * ρ.units z = scalarUnits μ := by
    calc
      z * ρ.units z = y⁻¹ * (r g * (x * ρ.units x) * ρ.units (r g)) * (ρ.units y)⁻¹ := by
        simp only [z, units_mul, units_inv]
        group
      _ = scalarUnits μ := by
        rw [hh]
        calc
          _ = y⁻¹ * y * (ρ.units y * scalarUnits μ) * (ρ.units y)⁻¹ := by group
          _ = _ := by rw [← (scalarUnits_commute μ (ρ.units y)).eq]; group
  let z₀ : ρ.similitudes := ⟨(z, μ), (ρ.mem_similitudes_iff_units _).mpr hz⟩
  have hpos := harrisRealMultiplier_pos_of_odd hn (C.realSimilitudesEquiv D.totallyRealBasis z₀)
  rw [C.realSimilitudesEquiv_multiplier] at hpos
  change (0 : ℝ) < ((c : ℚ) : ℝ) at hpos
  exact (LocallyStandardRegularForm.classOf_eq_iff (σ) s t).mpr
    ⟨g, c, by exact_mod_cast hpos, congrArg Units.val hr⟩

omit [IsScalarTower E F A] in
private theorem formHasseClass_eq_of_classOf_eq (s t : forms)
    (h : LocallyStandardRegularForm.classOf (σ) s = LocallyStandardRegularForm.classOf (σ) t) :
    D.formHasseClass s = D.formHasseClass t := by
  obtain ⟨g, c, _, h⟩ := (LocallyStandardRegularForm.classOf_eq_iff (σ) s t).mp h
  have h' : (σ).gramTransform (g, c) s.unit = t.unit := by
    rw [gramTransform_eq, mul_inv_eq_iff_eq_mul]
    exact Units.ext h
  obtain ⟨q, hq⟩ := (exists_gramAction_base_iff (b) (σ) s.unit t.unit).mpr ⟨(g, c), h'⟩
  exact Quotient.sound ((D.splittingOfForm s).cohomologous_of_rational_transform
    (D.splittingOfForm t) q hq)

/-- The locally standard Harris form class maps to the class of its
similitude splitting cocycle. -/
def harrisRegularFormToHasseKernel :
    HarrisRegularFormClasses D → NumberFieldHasseKernel ℚ G :=
  Quotient.lift (D.formHasseClass) (fun s t h =>
    D.formHasseClass_eq_of_classOf_eq s t (Quotient.sound h))

private theorem harrisRegularFormToHasseKernel_injective {Φ : (E →+* ℝ) → (F →+* ℂ)}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) :
    Function.Injective D.harrisRegularFormToHasseKernel := by
  have hf := fieldExtension_fpqc ℚ Ω
  let cover : Over (Spec (CommRingCat.of ℚ)) := U
  let : Surjective cover.hom := hf.1
  let : Flat cover.hom := hf.2.1
  let : QuasiCompact cover.hom := hf.2.2
  let : EffectiveEpi cover.hom := inferInstance
  intro a t h
  induction a using Quotient.inductionOn with
  | _ s =>
    induction t using Quotient.inductionOn with
    | _ t =>
      have hξ : (D.splittingOfForm s).cocycle.Cohomologous (D.splittingOfForm t).cocycle :=
        Quotient.exact h
      have hq := (D.splittingOfForm s).exists_rational_transform_of_cohomologous
        (D.splittingOfForm t) hξ
      exact D.classOf_eq_of_transform C s t ((exists_gramAction_base_iff (b) (σ) _ _).mp hq)

private theorem tensor_scalar_mul {A K : Type} [Ring A] [Algebra ℚ A]
    [CommRing K] [Algebra ℚ K] (r : ℚ) (m : A) :
    (1 : K) ⊗ₜ[ℚ] (algebraMap ℚ A r * m) =
      algebraMap K (K ⊗[ℚ] A) (algebraMap ℚ K r) * ((1 : K) ⊗ₜ[ℚ] m) := by
  change (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] K ⊗[ℚ] A) (algebraMap ℚ A r * m) = _
  rw [_root_.map_mul, AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ K]
  rfl

omit [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem exists_locallyStandardRegularForm_of_factors (m : Aˣ)
    (hm : (σ) (m : A) = (m : A))
    (hr : HasGramFactor (σ) m ℝ) (hf : HasGramFactor (σ) m Af) :
    ∃ (s : forms) (r : ℚˣ), s.unit = scalarUnits r * m := by
  obtain ⟨x, a, hx⟩ := hr
  obtain ⟨y, c, hy⟩ := hf
  let r : ℚˣ := if 0 < (a : ℝ) then 1 else -1
  let m' : Aˣ := scalarUnits r * m
  let a' : ℝ := (r : ℚ) * (a : ℝ)
  have hp : 0 < a' := by
    by_cases h : 0 < (a : ℝ)
    · simp [a', r, h]
    · have h' : (a : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt h) (Units.ne_zero a)
      simp [a', r, h, h']
  let q : ℝˣ := Units.mk0 (Real.sqrt a') (Real.sqrt_pos.mpr hp).ne'
  have hq : (q : ℝ) * (q : ℝ) = a' := by
    change Real.sqrt a' * Real.sqrt a' = _
    rw [← pow_two, Real.sq_sqrt hp.le]
  refine ⟨⟨m', ?_, ⟨scalarUnits q * x, ?_⟩,
    ⟨Units.map (algebraMap ℚ Af).toMonoidHom r * c, y, ?_⟩⟩, r, rfl⟩
  · change (σ) (algebraMap ℚ A (r : ℚ) * (m : A)) =
      algebraMap ℚ A (r : ℚ) * (m : A)
    rw [AlgebraInvolution.apply_mul, hm, AlgebraInvolution.apply_algebraMap, Algebra.commutes (r : ℚ) (m : A)]
  · change (1 : ℝ) ⊗ₜ[ℚ] (algebraMap ℚ A (r : ℚ) * (m : A)) =
      (algebraMap ℝ (ℝ ⊗[ℚ] A) (q : ℝ) * (x : ℝ ⊗[ℚ] A)) *
        (σ).baseChange ℝ (algebraMap ℝ (ℝ ⊗[ℚ] A) (q : ℝ) * (x : ℝ ⊗[ℚ] A))
    rw [tensor_scalar_mul, hx, AlgebraInvolution.apply_mul, AlgebraInvolution.apply_algebraMap]
    let w := (x : ℝ ⊗[ℚ] A) * (σ).baseChange ℝ x
    let i := algebraMap ℝ (ℝ ⊗[ℚ] A)
    calc
      _ = i a' * w := by
        change i ((r : ℚ) : ℝ) * (w * i (a : ℝ)) = _
        rw [← Algebra.commutes (a : ℝ) w, ← mul_assoc, ← _root_.map_mul]
      _ = _ := by
        rw [← hq, _root_.map_mul, mul_assoc (i (q : ℝ)), Algebra.commutes (q : ℝ) w]
        simp only [w, i, mul_assoc]
  · change (1 : Af) ⊗ₜ[ℚ] (algebraMap ℚ A (r : ℚ) * (m : A)) =
      algebraMap Af (Af ⊗[ℚ] A) (algebraMap ℚ Af (r : ℚ) * (c : Af)) *
        (y : Af ⊗[ℚ] A) * (σ).baseChange Af y
    rw [tensor_scalar_mul, hy, _root_.map_mul]
    rw [← Algebra.commutes (c : Af) ((y : Af ⊗[ℚ] A) * (σ).baseChange Af y)]
    simp only [mul_assoc]

set_option maxHeartbeats 1500000 in
private theorem harrisRegularFormToHasseKernel_surjective {Φ : (E →+* ℝ) → (F →+* ℂ)}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) (hD : D.IsDivision) :
    Function.Surjective D.harrisRegularFormToHasseKernel := by
  let : Smooth (G).X.hom := D.rationalGroupSchemeSmooth C
  let : IsAffineHom (G).X.hom := isAffineHom_of_isAffine _
  intro a
  induction a using Quotient.inductionOn with
  | _ ξ =>
    obtain ⟨ζ⟩ := ξ.val.exists_finiteGaloisRepresentative ξ.property
    obtain ⟨q⟩ := exists_similitudeGramDescent (b) (σ) ζ.cocycle
    let : Algebra ℚ Rat.infinitePlace.Completion :=
      InfinitePlace.Completion.instAlgebra Rat.infinitePlace ℚ
    let : CharZero Rat.infinitePlace.Completion :=
      charZero_of_injective_algebraMap (algebraMap ℚ Rat.infinitePlace.Completion).injective
    have hloc : (ζ.cocycle.baseChangePullback
        (algebraBaseMap ℚ (placeCompletion ℚ (.inl Rat.infinitePlace)))).IsTrivial :=
      ζ.locallyTrivial (.inl Rat.infinitePlace)
    rw [real_completion_baseMap] at hloc
    have hL : HasGramFactor (σ) q.gram Rat.infinitePlace.Completion :=
      q.gramAt_of_trivialPullback (b) (σ) hloc
    have hR : HasGramFactor (σ) q.gram ℝ :=
      HasGramFactor.map AdelicWeilRestriction.realRatCompletion.symm.toAlgHom hL
    have hf : HasGramFactor (σ) q.gram Af := by
      apply D.exists_harrisFiniteAdelicGram hD q.gram q.gram_symmetric
      intro v
      have hv : (ζ.cocycle.baseChangePullback (algebraBaseMap ℚ (placeCompletion ℚ (.inr v)))).IsTrivial :=
        ζ.locallyTrivial (.inr v)
      rw [finite_completion_baseMap] at hv
      exact q.gramAt_of_trivialPullback (b) (σ) hv
    obtain ⟨s, r, hr⟩ := D.exists_locallyStandardRegularForm_of_factors q.gram q.gram_symmetric hR hf
    have hq : (σ).gramTransform (1, r⁻¹) q.gram = s.unit := by
      rw [gramTransform_eq]
      change (1 : Aˣ) * q.gram * (σ).units 1 * (scalarUnits r⁻¹)⁻¹ = s.unit
      simp only [units_one, one_mul, mul_one, map_inv, inv_inv, hr]
      exact (scalarUnits_commute r q.gram).eq.symm
    obtain ⟨u, hu⟩ := (exists_gramAction_base_iff (b) (σ) _ _).mpr ⟨(1, r⁻¹), hq⟩
    let t := q.gramSplitting (b) (σ)
    have h₁ := ζ.cohomologous.trans ((q.cohomologous_splitting (b) (σ)).refine ζ.refinement)
    have h₂ := t.cocycle_refine ζ.refinement
    have h₃ := (t.refine ζ.refinement).cohomologous_of_rational_transform (D.splittingOfForm s) u hu
    exact ⟨LocallyStandardRegularForm.classOf (σ) s, Quotient.sound (h₁.trans (h₂.trans h₃)).symm⟩

/-- For the Harris division algebra the locally standard regular form
classes are in bijection with the rational similitude Hasse kernel. -/
def harrisRegularFormHasseEquiv {Φ : (E →+* ℝ) → (F →+* ℂ)}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) (hD : D.IsDivision) :
    HarrisRegularFormClasses D ≃ NumberFieldHasseKernel ℚ G :=
  Equiv.ofBijective D.harrisRegularFormToHasseKernel
    ⟨D.harrisRegularFormToHasseKernel_injective C, D.harrisRegularFormToHasseKernel_surjective C hD⟩

theorem card_harrisRegularFormClasses {Φ : (E →+* ℝ) → (F →+* ℂ)}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) (hD : D.IsDivision) :
    Nat.card (HarrisRegularFormClasses D) = Nat.card (NumberFieldHasseKernel ℚ G) :=
  Nat.card_congr (D.harrisRegularFormHasseEquiv C hD)

end Langlands.Shimura.CentralSimpleUnitaryData
