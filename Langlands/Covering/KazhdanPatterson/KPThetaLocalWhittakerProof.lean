import Langlands.Automorphic.AssociatedAdditiveInputs
import Langlands.Covering.KazhdanPatterson.BorelWhittakerSpan
import Langlands.Covering.KazhdanPatterson.KPThetaLocalWhittakerStatement
import Langlands.Covering.KazhdanPatterson.KPUnipotentLocalFamily
import Langlands.Covering.KazhdanPatterson.KPWhittakerCharacterScaling
import Langlands.Representation.Whittaker.PadicCharacterIndependence

/-! # Local Whittaker functionals from a global Whittaker coefficient -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory HarmonicAnalysis GlobalClassFieldTheory.Reciprocity
open Langlands.Global.HeckeFunctionalEquation
open NormalizedTwoCocycle.Extension (projection)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

section Domain

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type*} [Group E]

local notation "N" => FullUpper (Adeles K) r
local notation "Δ" => rationalPatternSubgroup K (fullUpperPattern (r := r)) fullUpperTransitive
local notation "D" => patternAdeleDomain K (fullUpperPattern (r := r)) fullUpperTransitive

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
private local instance : MeasurableSpace N := borel _
private local instance : BorelSpace N := ⟨rfl⟩
private local instance : SecondCountableTopology N :=
  (unitriangularPatternHomeomorph (R := Adeles K) fullUpperPattern
    fullUpperTransitive).secondCountableTopology

/-- The integral of a rationally left invariant integrand over the upper unipotent quotient
is unchanged by right translation of its argument. -/
private theorem fullUpper_setIntegral_mul_right (μ : Measure (Adeles K))
    (hμ : IsCovolumeOneAdeleHaar μ) (f : N → ℂ)
    (hf : ∀ (q : Δ) x, f (q.val * x) = f x) (a : N) :
    let ν := patternAdeleMeasure K fullUpperPattern fullUpperTransitive μ
    ∫ x in D, f (x * a) ∂ν = ∫ x in D, f x ∂ν := by
  let ν := patternAdeleMeasure K (fullUpperPattern (r := r)) fullUpperTransitive μ
  change (∫ x in D, f (x * a) ∂ν) = ∫ x in D, f x ∂ν
  have := hμ.1
  have : Countable Δ := countable_rationalPatternSubgroup K fullUpperPattern fullUpperTransitive
  have : ν.IsMulLeftInvariant := patternAdeleMeasure_isMulLeftInvariant K _ _ μ
  have : ν.IsMulRightInvariant := patternAdeleMeasure_isMulRightInvariant K _ _ μ
  have hD := isFundamentalDomain_patternAdeleDomain K fullUpperPattern fullUpperTransitive ν
  let e := Equiv.mulRight a
  have he : IsFundamentalDomain Δ (e '' D) ν := by
    rw [e.image_eq_preimage_symm]
    exact hD.preimage_of_equiv (measurePreserving_mul_right ν a⁻¹).quasiMeasurePreserving
      Function.bijective_id (fun q x => by
        change (q.val * x) * a⁻¹ = q.val * (x * a⁻¹)
        exact mul_assoc _ _ _)
  calc
    _ = ∫ x in e '' D, f x ∂ν :=
      ((measurePreserving_mul_right ν a).setIntegral_image_emb
        (measurableEmbedding_mulRight a) f D).symm
    _ = _ := he.setIntegral_eq hD hf

private theorem whittakerDomainIntegral_lift_mul (l : upperUnipotent r (Adeles K) →* E)
    (ψ : AddChar (Adeles K) Circle) (hψK : ∀ x : K, ψ (algebraMap K (Adeles K) x) = 1)
    (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ) (φ : E → ℂ)
    (hφ : ∀ (q : upperUnipotent r K) x, φ (l (rationalUpperUnipotent q) * x) = φ x)
    (a : upperUnipotent r (Adeles K)) (g : E) :
    borelWhittakerDomainIntegral l ψ μ φ (l a * g) =
      (borelSimpleRootCharacter ψ a : ℂ) * borelWhittakerDomainIntegral l ψ μ φ g := by
  let ν := patternAdeleMeasure K (fullUpperPattern (r := r)) fullUpperTransitive μ
  let χ := borelSimpleRootCharacter (r := r) ψ
  let a₀ := (fullUpperEquiv (R := Adeles K) (r := r)).symm a
  let f : N → ℂ := fun x => φ (l x.val * g) * ((χ x.val)⁻¹ : Circle)
  have hf (q : Δ) (x : N) : f (q.val * x) = f x := by
    obtain ⟨y, hy⟩ := q.property
    change φ (l (q.val.val * x.val) * g) * ((χ (q.val.val * x.val))⁻¹ : Circle) =
      φ (l x.val * g) * ((χ x.val)⁻¹ : Circle)
    rw [← hy]
    change φ (l (rationalUpperUnipotent y.val * x.val) * g) *
      ((χ (rationalUpperUnipotent y.val * x.val))⁻¹ : Circle) =
        φ (l x.val * g) * ((χ x.val)⁻¹ : Circle)
    rw [map_mul l, mul_assoc, hφ, map_mul χ, borelSimpleRootCharacter_rational hψK, one_mul]
  have he (x : N) :
      φ (l x.val * (l a * g)) * ((χ x.val)⁻¹ : Circle) = (χ a : ℂ) * f (x * a₀) := by
    change _ = (χ a : ℂ) * (φ (l (x.val * a) * g) * ((χ (x.val * a))⁻¹ : Circle))
    rw [map_mul l, mul_assoc (l x.val), map_mul χ, mul_inv_rev, Circle.coe_mul]
    symm
    calc
      _ = ((χ a : ℂ) * ((χ a)⁻¹ : Circle)) * (φ (l x.val * (l a * g)) *
          ((χ x.val)⁻¹ : Circle)) := by ring
      _ = _ := by rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  unfold borelWhittakerDomainIntegral
  simp only [AddChar.map_neg_eq_inv, ← borelSimpleRootCharacter_apply]
  change (∫ x in D, φ (l x.val * (l a * g)) * ((χ x.val)⁻¹ : Circle) ∂ν) =
    (χ a : ℂ) * ∫ x in D, f x ∂ν
  simp only [he, integral_const_mul]
  exact congrArg (fun z : ℂ => (χ a : ℂ) * z) (fullUpper_setIntegral_mul_right μ hμ f hf a₀)

private theorem whittakerDomainIntegral_rightTranslation (l : upperUnipotent r (Adeles K) →* E)
    (ψ : AddChar (Adeles K) Circle) (μ : Measure (Adeles K)) (φ : E → ℂ) (t g : E) :
    borelWhittakerDomainIntegral l ψ μ (Whittaker.rightTranslation ℂ E t φ) g =
      borelWhittakerDomainIntegral l ψ μ φ (g * t) := by
  unfold borelWhittakerDomainIntegral
  exact integral_congr_ae (Eventually.of_forall fun x => by
    change φ ((l x.val * g) * t) * _ = φ (l x.val * (g * t)) * _
    rw [mul_assoc])

end Domain

section Character

variable {K : Type u} [Field K] [NumberField K]

private theorem kpAdeleSingle_finite (v : Global.FinitePlace K) (x : placeCompletion K (.inl v)) :
    kpAdeleSingle (.inl v) x = finiteAdditiveInclusion K v (finitePlaceCompletionRingEquiv v x) := by
  classical
  apply Prod.ext
  · funext w
    change RestrictedProduct.single (kpNumberFieldIntegralRings (K := K)) (.inl v) x (.inr w) = 0
    rw [RestrictedProduct.single_eq_of_ne _ _ (by simp)]
  · apply FiniteAdeleRing.ext K
    intro w
    change finitePlaceCompletionRingEquiv w
      (RestrictedProduct.single (kpNumberFieldIntegralRings (K := K)) (.inl v) x (.inl w)) =
        Pi.single (M := FiniteCompletion K) v (finitePlaceCompletionRingEquiv v x) w
    by_cases h : w = v
    · subst w
      rw [RestrictedProduct.single_eq_same, Pi.single_eq_same]
    · rw [RestrictedProduct.single_eq_of_ne _ _ (Sum.inl_injective.ne h),
        Pi.single_eq_of_ne h]
      change (finitePlaceCompletionRingEquiv w) (0 : (HeightOneSpectrum.adicAbv K w).Completion) = 0
      exact (finitePlaceCompletionRingEquiv w).map_zero

private def kpStandardLocalCharacter (v : Global.FinitePlace K) :
    UnitaryAdditiveCharacter (placeCompletion K (.inl v)) :=
  (finiteAdditiveComponent (standardGlobalAdditiveCharacter K) v
    (finiteAdditiveRestriction_standardGlobalAdditiveCharacter_ne_one K v)).comapSurjective
      (finitePlaceCompletionRingEquiv v).toAddMonoidHom
      (finitePlaceCompletionContinuousMulEquiv v).continuous
      (finitePlaceCompletionRingEquiv v).surjective

private theorem kpStandardLocalCharacter_apply (v : Global.FinitePlace K) (x : placeCompletion K (.inl v)) :
    kpStandardLocalCharacter v x = standardGlobalAdditiveCharacter K (kpAdeleSingle (.inl v) x) := by
  rw [kpAdeleSingle_finite]
  rfl

private theorem exists_scale_kpStandardLocalCharacter (v : Global.FinitePlace K)
    (χ : UnitaryAdditiveCharacter (placeCompletion K (.inl v))) :
    ∃ a : (placeCompletion K (.inl v))ˣ, (kpStandardLocalCharacter v).scale a = χ := by
  let e : placeCompletion K (.inl v) ≃+* FiniteCompletion K v := finitePlaceCompletionRingEquiv v
  let ψ₀ := finiteAdditiveComponent (standardGlobalAdditiveCharacter K) v
    (finiteAdditiveRestriction_standardGlobalAdditiveCharacter_ne_one K v)
  let χ₀ : UnitaryAdditiveCharacter (FiniteCompletion K v) :=
    χ.comapSurjective e.symm.toAddMonoidHom (finitePlaceCompletionContinuousMulEquiv v).symm.continuous
      e.symm.surjective
  obtain ⟨a, ha⟩ := (CompletionPadic.topologicalData v).exists_unit_scale_eq ψ₀ χ₀
  refine ⟨Units.map e.symm.toMonoidHom a, UnitaryAdditiveCharacter.ext fun x => ?_⟩
  have hx := congrArg (fun θ : UnitaryAdditiveCharacter (FiniteCompletion K v) => θ (e x)) ha
  change ψ₀ ((a : FiniteCompletion K v) * e x) = χ (e.symm (e x)) at hx
  change ψ₀ (e (e.symm (a : FiniteCompletion K v) * x)) = χ x
  rw [e.map_mul, e.apply_symm_apply]
  simpa only [e.symm_apply_apply] using hx

end Character

/-- A linear functional that detects the isotypic space detects the image of one
equivariant map from its local representation. -/
private theorem exists_detected_intertwiner
    {G E V : Type*} [Group G] [Group E] [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ G V} {j : G →* E} {W C : Submodule ℂ (E → ℂ)}
    (hIso : IsRightTranslationIsotypic π j W) (hWC : W ≤ C) (A : C →ₗ[ℂ] ℂ)
    {φ : E → ℂ} (hφ : φ ∈ W) (hnz : A ⟨φ, hWC hφ⟩ ≠ 0) :
    ∃ (T : V →ₗ[ℂ] (E → ℂ)) (hT : ∀ z, T z ∈ W),
      (∀ k z, T (π k z) = Whittaker.rightTranslation ℂ E (j k) (T z)) ∧
      ∃ z, A ⟨T z, hWC (hT z)⟩ ≠ 0 := by
  let Hom : Set (V →ₗ[ℂ] (E → ℂ)) :=
    { T | (∀ z, T z ∈ W) ∧ ∀ k z, T (π k z) = Whittaker.rightTranslation ℂ E (j k) (T z) }
  have hspan : W ≤ ⨆ T ∈ Hom, LinearMap.range T := hIso.2
  by_contra hnone
  have hle : W ≤ (LinearMap.ker A).map C.subtype := by
    refine hspan.trans (iSup_le fun T => iSup_le fun (hT : T ∈ Hom) => ?_)
    rintro _ ⟨z, rfl⟩
    refine ⟨⟨T z, hWC (hT.1 z)⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
    by_contra h
    exact hnone ⟨T, hT.1, hT.2, z, h⟩
  obtain ⟨f, hf, heq⟩ := hle hφ
  exact hnz ((Subtype.ext heq : f = ⟨φ, hWC hφ⟩) ▸ hf)

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "Sᵥ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "eᵥ" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "jᵥ" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

private theorem finitePlace_factor (v : Global.FinitePlace K) (g : (D₀).cocycle.Extension) :
    ∃ b t, g = b * jᵥ t ∧ ∀ x, Commute b (jᵥ x) := by
  classical
  obtain ⟨y, rfl⟩ := (D₀).coverMap_surjective g
  let i : KTheory.NumberFieldPlace K := .inl v
  let single := RestrictedProduct.mulSingle (D₀).liftedLevel i
  let z := y * (single (y i))⁻¹
  have hz : z i = 1 := by
    change y i * (single (y i) i)⁻¹ = 1
    rw [RestrictedProduct.mulSingle_eq_same, mul_inv_cancel]
  refine ⟨(D₀).coverMap z, eᵥ (y i), ?_, fun x => ?_⟩
  · change (D₀).coverMap y = (D₀).coverMap z * (D₀).coverMap (single ((eᵥ).symm (eᵥ (y i))))
    rw [MulEquiv.symm_apply_apply, ← map_mul]
    simp [z]
  · change Commute ((D₀).coverMap z) ((D₀).coverMap (single ((eᵥ).symm x)))
    apply Commute.map
    show z * single ((eᵥ).symm x) = single ((eᵥ).symm x) * z
    apply RestrictedProduct.ext
    intro w
    change z w * single ((eᵥ).symm x) w = single ((eᵥ).symm x) w * z w
    by_cases hw : w = i
    · subst w
      rw [hz, one_mul, mul_one]
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw, mul_one, one_mul]

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (r + 1) γ)

set_option hygiene false in
local notation "hA" => (fun a : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

set_option hygiene false in
local notation "U" => kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ

set_option maxHeartbeats 1600000 in
private theorem finitePlace_lift_and_character (v : Global.FinitePlace K)
    (Dv : LocalSplitData (projection Sᵥ))
    (L : upperUnipotent (r + 1) (Adeles K) →* (D₀).cocycle.Extension)
    (hL : letI := (D₀).adelicTopology; IsCompatibleBorelLift U L)
    (x : kpWhittakerSubgroup Sᵥ Dv (kpFinitePlace_natCast_ne_zero v)) :
    ∃ a, L a = jᵥ x.val ∧
      (borelSimpleRootCharacter (standardGlobalAdditiveCharacter K).toAddChar a : ℂ) =
        (kpWhittakerCharacter Sᵥ Dv (kpFinitePlace_natCast_ne_zero v)
          (kpStandardLocalCharacter v) x : ℂ) := by
  classical
  let := (D₀).adelicTopology
  let i : KTheory.NumberFieldPlace K := .inl v
  let hn := kpFinitePlace_natCast_ne_zero (n := n) v
  let u : upperUnipotent (r + 1) (placeCompletion K i) :=
    ⟨projection Sᵥ x.val, kpParabolicRadical_projection_mem_upperUnipotent Sᵥ Dv hn _ x.property⟩
  let X := u.val.val.map (kpAdeleSingle i)
  let a := borelMatrixUpperUnipotent X
  refine ⟨a, ?_, ?_⟩
  · let l : upperUnipotent (r + 1) (KTheory.placeCompletion K i) →*
        ((D₀).localCocycle i).Extension :=
      (eᵥ).symm.toMonoidHom.comp (kpUpperUnipotentLift Sᵥ hn)
    let l' := kpLocalUpperUnipotentLift D₀ hA i
    let q := projection ((D₀).localCocycle i)
    have hproj (w : upperUnipotent (r + 1) (placeCompletion K i)) : q (l w) = q (l' w) := by
      have he := WeilHilbertSymbol.kpFinitePlaceCoverEquiv_right hζ v c hc ρ hJ s hs
        ((eᵥ).symm (kpUpperUnipotentLift Sᵥ hn w))
      rw [MulEquiv.apply_symm_apply] at he
      change projection ((D₀).localCocycle i) ((eᵥ).symm (kpUpperUnipotentLift Sᵥ hn w)) =
        projection ((D₀).localCocycle i) (kpLocalUpperUnipotentLift D₀ hA i w)
      rw [projection_kpLocalUpperUnipotentLift]
      exact he.symm.trans (projection_kpUpperUnipotentLift Sᵥ hn w)
    have hLift : l = l' := by
      refine MonoidHom.ext fun w => ?_
      obtain ⟨y, hy⟩ :=
        (upperUnipotentPowerEquiv (F := KTheory.placeCompletion K i) n hn).surjective w
      change y ^ n = w at hy
      calc
        l w = l y ^ n := (congrArg l hy.symm).trans (l.map_pow y n)
        _ = l' y ^ n := pow_eq_of_map_eq_of_central_kernel n q
          ((D₀).localCocycle i).ker_projection_le_center
          (((D₀).localCocycle i).ker_projection_pow n hA) (hproj y)
        _ = l' w := ((congrArg l' hy.symm).trans (l'.map_pow y n)).symm
    have hx : (eᵥ).symm x.val = kpLocalUpperUnipotentLift D₀ hA i u := by
      have hu : kpUpperUnipotentLift Sᵥ hn u = x.val :=
        kpUpperUnipotentLift_projection Sᵥ Dv hn x.property u.property
      exact (congrArg (eᵥ).symm hu.symm).trans (DFunLike.congr_fun hLift u)
    have hLa : L a = (D₀).coverMap (kpUnipotentLocalFamily D₀ hA a) := by
      change L (borelMatrixUpperUnipotent X) = _
      rw [← borelUnipotentLift_eq_compatible U L hL X]
      exact borelUnipotentLift_eq_coverMap_kpUnipotentLocalFamily D₀ hA hOpen hπ σ hσ X
    rw [hLa]
    change _ = (D₀).coverMap (RestrictedProduct.mulSingle (D₀).liftedLevel i ((eᵥ).symm x.val))
    apply congrArg (D₀).coverMap
    apply RestrictedProduct.ext
    intro w
    rw [kpUnipotentLocalFamily_apply]
    have hwEval : kpUpperUnipotentEval w a =
        Pi.mulSingle (M := fun p => ↥(upperUnipotent (r + 1) (KTheory.placeCompletion K p))) i u w := by
      apply unitriangularEntryEquiv.injective
      funext ⟨⟨j, k⟩, hjk⟩
      change (kpUpperUnipotentEval w (borelMatrixUpperUnipotent X)).val.val j k = _
      rw [kpUpperUnipotentEval_borelMatrixUpperUnipotent_apply _ _ hjk]
      change kpAdeleEval w (kpAdeleSingle i (u.val.val j k)) = _
      rw [kpAdeleEval_kpAdeleSingle]
      by_cases hw : w = i
      · subst w
        rw [Pi.single_eq_same, Pi.mulSingle_eq_same]
        rfl
      · rw [Pi.single_eq_of_ne hw, Pi.mulSingle_eq_of_ne hw]
        exact (Matrix.one_apply_ne hjk.ne).symm
    rw [hwEval]
    by_cases hw : w = i
    · subst w
      rw [Pi.mulSingle_eq_same, RestrictedProduct.mulSingle_eq_same, hx]
    · rw [Pi.mulSingle_eq_of_ne hw, RestrictedProduct.mulSingle_eq_of_ne _ _ hw, map_one]
  · let su : (HeightOneSpectrum.adicAbv K v).Completion :=
      ∑ j : Fin r, (projection Sᵥ x.val).val j.castSucc j.succ
    have hsum : simpleRootEntrySum (a.val.val) = kpAdeleSingle i su := by
      change simpleRootEntrySum (a.val.val) =
        kpAdeleSingle i (∑ j : Fin r, u.val.val j.castSucc j.succ)
      rw [simpleRootEntrySum_borelMatrixUpperUnipotent, simpleRootEntrySum_eq_sum, Fin.sum_univ_castSucc,
        map_sum]
      simp only [Fin.val_last, show ¬ r + 1 < r + 1 from lt_irrefl _, dite_false, add_zero,
        Fin.val_castSucc]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact dite_eq_left (Nat.succ_lt_succ j.isLt)
    rw [borelSimpleRootCharacter_apply, hsum]
    calc
      _ = (kpStandardLocalCharacter v).complex su :=
        congrArg (fun z : Circle => (z : ℂ)) (kpStandardLocalCharacter_apply v su).symm
      _ = _ := (kpWhittakerCharacter_apply Sᵥ Dv hn (kpStandardLocalCharacter v) x).symm

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 512 in
/-- The global coefficient of a locally isotypic space gives nonzero Whittaker functionals
on every realization of the indicated finite component. -/
private theorem kpThetaLocalWhittakerProperties
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε) [CompactSpace (AdeleQuotient K)] :
    KPThetaLocalWhittakerProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ := by
  classical
  intro ω W hW hNonzero v hIsotypic
  unfold KPFinitePlaceWhittakerRankSatisfies
  intro Dv he P hP g hg
  have hIsoAtPlace := hIsotypic Dv he P hP g hg
  dsimp only at hIsoAtPlace ⊢
  intro μ hμ I hI ψv
  -- The two quantifier blocks use the same local intertwining data.
  have hIso := hIsoAtPlace (by with_reducible exact μ) (by with_reducible exact hμ)
    (by with_reducible exact I) (by with_reducible exact hI)
  let := Dv.topology
  let := (D₀).adelicTopology
  have := (D₀).adelic_isTopologicalGroup hOpen
  let ψ := (standardGlobalAdditiveCharacter K).toAddChar
  have hψ : Continuous ψ := (standardGlobalAdditiveCharacter K).continuous_toFun
  have hψK : ∀ x : K, ψ (algebraMap K (Adeles K) x) = 1 :=
    standardGlobalAdditiveCharacter_diagonal K
  obtain ⟨φ, hφ, hφ₀⟩ := hNonzero ψ hψ hψK (CuspidalWhittaker.exists_adelicCharacter_ne_one K)
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hφ₀
  obtain ⟨L, hLc, hL, hLrat⟩ := exists_continuous_compatibleBorelLift D₀ hOpen hπ hA σ hσ
  obtain ⟨ν, hν⟩ := exists_isCovolumeOneAdeleHaar K
  let : MeasurableSpace (Adeles K) := borel _
  let C := continuousRationalInvariantFunctions σ
  have hWC : W ≤ C := fun f hf => ⟨(hW f hf).1, (hW f hf).2.2.1⟩
  let A (b : (D₀).cocycle.Extension) : C →ₗ[ℂ] ℂ :=
    { toFun := fun f => borelWhittakerDomainIntegral L ψ ν f.val b
      map_add' := fun f f' => borelWhittakerDomainIntegral_add L hLc ψ hψ ν hν f.property.1 f'.property.1 b
      map_smul' := fun z f => borelWhittakerDomainIntegral_const_mul L ψ ν z f.val b }
  have ha₁ : A a ⟨φ, hWC hφ⟩ ≠ 0 := by
    have hf := borelWhittakerCoefficient_eq_borelWhittakerDomainIntegral U L hLc hL hLrat
      ψ hψ hψK (hWC hφ) ν hν a
    change borelWhittakerDomainIntegral L ψ ν φ a ≠ 0
    rw [← hf]
    exact ha
  let V := (kpPrincipalSeriesIntertwinerImage (kpFinitePlace_natCast_ne_zero v) I).obj
  let π := V.representation
  obtain ⟨T, hTW, hT, z, hz⟩ :=
    exists_detected_intertwiner (π := π) (j := jᵥ) (by with_reducible exact hIso) hWC (A a) hφ ha₁
  obtain ⟨b, t, hab, hb⟩ := finitePlace_factor hζ c hc ρ hJ s hs v a
  let ℓ := (A b).comp (T.codRestrict C (fun y => hWC (hTW y)))
  have hℓnz : ℓ (π t z) ≠ 0 := by
    change borelWhittakerDomainIntegral L ψ ν (T (π t z)) b ≠ 0
    rw [hT, whittakerDomainIntegral_rightTranslation, ← hab]
    exact hz
  have hℓ : ℓ ∈ kpWhittakerFunctionals Sᵥ Dv (kpFinitePlace_natCast_ne_zero v)
      (kpStandardLocalCharacter v) π := by
    apply (mem_kpWhittakerFunctionals _ _ _ _ _ _).mpr
    intro x y
    obtain ⟨q, hq, hχ⟩ := finitePlace_lift_and_character hζ c hc ρ hJ s hs hOpen hπ σ hσ v Dv L hL x
    change borelWhittakerDomainIntegral L ψ ν (T (π x.val y)) b =
      (kpWhittakerCharacter Sᵥ Dv (kpFinitePlace_natCast_ne_zero v) (kpStandardLocalCharacter v) x : ℂ) *
        borelWhittakerDomainIntegral L ψ ν (T y) b
    rw [hT, whittakerDomainIntegral_rightTranslation, (hb x.val).eq, ← hq, ← hχ]
    exact whittakerDomainIntegral_lift_mul L ψ hψK ν hν (T y)
      (fun p e => by rw [hLrat]; exact (hW (T y) (hTW y)).2.2.1 p.val e) q b
  obtain ⟨d, hd⟩ := exists_scale_kpStandardLocalCharacter v ψv
  let rankFor (χ : UnitaryAdditiveCharacter (HeightOneSpectrum.adicAbv K v).Completion) :=
    Module.rank ℂ (kpWhittakerFunctionals (F := (HeightOneSpectrum.adicAbv K v).Completion)
      Sᵥ Dv (kpFinitePlace_natCast_ne_zero v) χ π)
  with_reducible change 0 < rankFor ψv
  calc
    0 < rankFor (kpStandardLocalCharacter v) := (rank_pos_iff_exists_ne_zero (R := ℂ)).mpr
      ⟨⟨ℓ, hℓ⟩, fun h => hℓnz (congrArg (fun m => m.val (π t z)) h)⟩
    _ = rankFor ((kpStandardLocalCharacter v).scale d) :=
      rank_kpWhittakerFunctionals_scale Dv (kpFinitePlace_natCast_ne_zero v)
        (kpStandardLocalCharacter v) d π
    _ = rankFor ψv := congrArg rankFor hd

end Cover

/-- Local Whittaker functionals on each finite realization of the locally isotypic space. -/
theorem kpThetaLocalWhittaker : KPThetaLocalWhittakerStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  exact kpThetaLocalWhittakerProperties hζ c hc ρ hJ s hs hOpen hπ _ _ ε hε

end Langlands.KazhdanPatterson
