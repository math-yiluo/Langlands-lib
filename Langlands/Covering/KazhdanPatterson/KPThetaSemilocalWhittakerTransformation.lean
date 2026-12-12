import Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerRankOneStatement
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteLocalImages
import Langlands.Covering.KazhdanPatterson.AdelicPlaceVanishing
import Langlands.Covering.KazhdanPatterson.KPThetaLocalWhittakerProof
import Langlands.Representation.FiniteTensorIsotypy

/-!
# Local ingredients of the semilocal factorization of the Whittaker coefficient
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory HarmonicAnalysis GlobalClassFieldTheory.Reciprocity
open Langlands.Global.HeckeFunctionalEquation
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold TensorProduct RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

section Local

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
  {hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v))}
  {ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K}
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v))}
  {hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v)}
  {s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension}
  {hs : ∀ v (x : J v), (s v x).right = x.val}

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "E₀" => (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension

/-- Right translation on functions on the adelic cover through the inclusion `j_v` of the local
cover at `v`. -/
def kpFinitePlaceRightTranslation (v : HeightOneSpectrum (𝓞 K)) :
    Representation ℂ (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension
      (E₀ → ℂ) :=
  (Whittaker.rightTranslation ℂ E₀).comp
    (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs)

theorem kpFinitePlaceRightTranslation_apply (v : HeightOneSpectrum (𝓞 K))
    (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension) (f : E₀ → ℂ)
    (e : E₀) :
    kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) v g f e =
      f (e * WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g) :=
  rfl

/-- The inclusions of the local covers at two distinct finite places commute. -/
theorem kpFinitePlaceAdelicEmbedding_commute {v w : HeightOneSpectrum (𝓞 K)} (hvw : v ≠ w)
    (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
    (h : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ w c hc ρ).Extension) :
    WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g *
        WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ w c hc ρ hJ s hs h =
      WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ w c hc ρ hJ s hs h *
        WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g := by
  classical
  have hcoord : (D₀).placeCoordinate (.inl v)
      (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ w c hc ρ hJ s hs h) = 1 :=
    kpFinitePlaceAdelicEmbedding_right_of_ne hζ c hc ρ hJ s hs w h
      (fun hh => hvw (Sum.inl_injective hh))
  exact (RestrictedProductCocycleData.mul_localEmbedding_comm_of_placeCoordinate_eq_one D₀ hcoord
    ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).symm g)).symm

/-- The right translations through the local covers at the places of `S` commute. -/
theorem commuting_kpFinitePlaceRightTranslation (S : Finset (HeightOneSpectrum (𝓞 K))) :
    RestrictedTensor.CyclicEvaluation.Commuting
      (fun v : S => kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs)
        v.1) := by
  intro v w hvw g h f
  dsimp only
  funext e
  simp only [kpFinitePlaceRightTranslation_apply, mul_assoc]
  rw [kpFinitePlaceAdelicEmbedding_commute (fun h' => hvw (Subtype.ext h'))]

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
  {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}

/-- The representation of the local cover at `v` on the space of a realization. -/
def KPFinitePlaceRealization.rep {v : HeightOneSpectrum (𝓞 K)}
    (R : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v) :
    Representation ℂ (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension
      R.space.obj :=
  letI := R.Dv.topology
  R.space.obj.representation

/-- The action of `kpRealizationTensorRep` is the action on one factor of the tensor product. -/
theorem kpRealizationTensorRep_eq_slotRep {S : Finset (HeightOneSpectrum (𝓞 K))}
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w) (v : S) :
    kpRealizationTensorRep R v =
      TensorIsotypy.slotRep (fun w : S => (R w).rep) v := by
  unfold kpRealizationTensorRep TensorIsotypy.slotRep KPFinitePlaceRealization.rep
  congr 1
  congr 1
  congr 1
  exact Subsingleton.elim _ _

end Local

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

/-- The component at the finite place `v` of a nontrivial additive character `Ψ` of `𝔸_K` trivial
on `K`, as a character of the completion `K_v`. -/
def kpFiniteLocalAdditiveCharacter (Ψ : UnitaryAdditiveCharacter (Adeles K))
    (hdiag : ∀ k : K, Ψ (diagonal K k) = 1) (v : Global.FinitePlace K) :
    UnitaryAdditiveCharacter (placeCompletion K (.inl v)) :=
  (finiteAdditiveComponent Ψ v (finiteAdditiveRestriction_ne_one Ψ hdiag v)).comapSurjective
      (finitePlaceCompletionRingEquiv v).toAddMonoidHom
      (finitePlaceCompletionContinuousMulEquiv v).continuous
      (finitePlaceCompletionRingEquiv v).surjective

theorem kpFiniteLocalAdditiveCharacter_apply (Ψ : UnitaryAdditiveCharacter (Adeles K))
    (hdiag : ∀ k : K, Ψ (diagonal K k) = 1) (v : Global.FinitePlace K)
    (x : placeCompletion K (.inl v)) :
    kpFiniteLocalAdditiveCharacter Ψ hdiag v x = Ψ (kpAdeleSingle (.inl v) x) := by
  rw [kpAdeleSingle_finite]
  rfl

end Character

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
local notation "𝒰" => kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ

set_option maxHeartbeats 1600000 in
private theorem finitePlace_lift_and_character (v : Global.FinitePlace K)
    (Ψ : UnitaryAdditiveCharacter (Adeles K)) (hdiag : ∀ k : K, Ψ (diagonal K k) = 1)
    (Dv : LocalSplitData (projection Sᵥ))
    (L : upperUnipotent (r + 1) (Adeles K) →* (D₀).cocycle.Extension)
    (hL : letI := (D₀).adelicTopology; IsCompatibleBorelLift 𝒰 L)
    (x : kpWhittakerSubgroup Sᵥ Dv (kpFinitePlace_natCast_ne_zero v)) :
    ∃ a, L a = jᵥ x.val ∧
      (borelSimpleRootCharacter Ψ.toAddChar a : ℂ) =
        (kpWhittakerCharacter Sᵥ Dv (kpFinitePlace_natCast_ne_zero v)
          (kpFiniteLocalAdditiveCharacter Ψ hdiag v) x : ℂ) := by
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
      rw [← borelUnipotentLift_eq_compatible 𝒰 L hL X]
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
      _ = (kpFiniteLocalAdditiveCharacter Ψ hdiag v).complex su :=
        congrArg (fun z : Circle => (z : ℂ)) (kpFiniteLocalAdditiveCharacter_apply Ψ hdiag v su).symm
      _ = _ := (kpWhittakerCharacter_apply Sᵥ Dv hn (kpFiniteLocalAdditiveCharacter Ψ hdiag v) x).symm

section Realization

variable {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
  {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {v : HeightOneSpectrum (𝓞 K)}

omit [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension] in
/-- A realization of `V₀(ω_v)` is an exceptional realization in the sense of
`IsKPFinitePlaceExceptionalRealization`. -/
theorem KPFinitePlaceRealization.isExceptionalRealization
    (R : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v) :
    IsKPFinitePlaceExceptionalRealization hζ c hc ρ hJ s hs ε hε ω v R.Dv R.P R.g R.hg R.I :=
  ⟨R.isHomeomorph, R.centralCharacter_eq, R.μ, R.isHaarMeasure, R.hasIntegral⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
omit [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension] in
/-- For an exceptional `ω`, the representation of a realization of `V₀(ω_v)` is irreducible. -/
theorem KPFinitePlaceRealization.isIrreducible_rep
    (hcoeff : ∀ (w : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K w)ˣ),
      ρ w (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)
    (hω : IsKPAdelicExceptionalCharacter D₀ c ω)
    (R : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v) : R.rep.IsIrreducible := by
  have h := isIrreducible_kpFinitePlaceLocalImage_of_pos hζ c hc ρ hJ s hs ε hε hcoeff
    (Nat.succ_pos r) hω (v := v) (Dv := R.Dv) (P := R.P) (g := R.g) (hg := R.hg) (I := R.I)
    R.isExceptionalRealization
  unfold KPFinitePlaceRealization.rep
  with_reducible_and_instances exact h

omit [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension] in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- The image of an intertwining map of principal series of the local cover at a finite place is
admissible, as a subrepresentation of the admissible target principal series. -/
theorem isAdmissible_kpFinitePlaceIntertwinerImage
    {Dv : LocalSplitData (projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ))}
    {P Q : KPPrincipalSeriesCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) Dv
      (kpFinitePlaceCoefficientCharacter hζ v ε hε)}
    (I : KPPrincipalSeriesIntertwiner (kpFinitePlace_natCast_ne_zero v) P Q) :
    letI := Dv.topology
    IsAdmissible
      (kpPrincipalSeriesIntertwinerImage (kpFinitePlace_natCast_ne_zero v) I).obj.representation := by
  let := Dv.topology
  let V := (Q.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj
  have hV : V.IsAdmissible := Q.isAdmissible_principalSeries _
  unfold SmoothRep.IsAdmissible at hV
  have ha : IsAdmissible (V.subrepresentation I.range).representation := by
    with_reducible_and_instances
      exact isAdmissible_of_injective (SmoothRep.hom (V.subtype I.range))
        (V.subtype_injective I.range) hV
  change IsAdmissible (V.subrepresentation I.range).representation
  exact ha

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
omit [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension] in
/-- The representation of a realization of `V₀(ω_v)` is admissible. -/
theorem KPFinitePlaceRealization.isAdmissible_rep
    (R : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v) :
    letI := R.Dv.topology
    IsAdmissible R.rep := by
  have h := isAdmissible_kpFinitePlaceIntertwinerImage hζ c hc ρ (v := v) (ε := ε) (hε := hε) R.I
  unfold KPFinitePlaceRealization.rep
  with_reducible_and_instances exact h

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
omit [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension] in
/-- For an exceptional `ω`, the self-intertwiners of the representation of a realization of
`V₀(ω_v)` are scalars. -/
theorem KPFinitePlaceRealization.exists_eq_smul_id
    (hcoeff : ∀ (w : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K w)ˣ),
      ρ w (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)
    (hω : IsKPAdelicExceptionalCharacter D₀ c ω)
    (R : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v)
    (φ : R.rep.IntertwiningMap R.rep) :
    ∃ a : ℂ, φ = a • Representation.IntertwiningMap.id R.rep := by
  let := R.Dv.topology
  obtain ⟨a, ha, -⟩ := admissibleSchur_scalarEndomorphism R.rep
    (KPFinitePlaceRealization.isAdmissible_rep hζ c hc ρ hJ s hs R)
    (KPFinitePlaceRealization.isIrreducible_rep hζ c hc ρ hJ s hs hcoeff hω R) φ
  exact ⟨a, ha⟩

end Realization

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
omit [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension] in
/-- Right translation isotypy of a submodule `W` at a place `v` of `S`, for the image of the
intertwiner of the realization at `v`, places `W` in the sum of the ranges of the
`G_v`-equivariant maps from the space of the realization at `v` into `W`, in the form used by
`TensorIsotypy.range_jointEval`. -/
theorem KPFinitePlaceRealization.le_iSup_factorIntertwiners
    {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {S : Finset (HeightOneSpectrum (𝓞 K))}
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w) (v : S)
    (W : Submodule ℂ ((D₀).cocycle.Extension → ℂ))
    (h : letI := (R v).Dv.topology
      IsRightTranslationIsotypic
        (kpPrincipalSeriesIntertwinerImage (kpFinitePlace_natCast_ne_zero v.1)
          (R v).I).obj.representation
        (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs) W) :
    W ≤ ⨆ T ∈ TensorIsotypy.factorIntertwiners (fun w : S => (R w).rep)
      (fun w : S => kpFinitePlaceRightTranslation (hζ := hζ) (c := c) (hJ := hJ) (hs := hs) w.1)
      W v, LinearMap.range T := by
  have h2 := h.2
  unfold TensorIsotypy.factorIntertwiners KPFinitePlaceRealization.rep
    kpFinitePlaceRightTranslation
  with_reducible_and_instances exact h2

set_option maxHeartbeats 800000 in
/-- **The Whittaker coefficient transforms under the local Whittaker subgroups**: for a linear
map `T` from the tensor product of realizations at the places of `S` into continuous rationally
invariant functions, intertwining the action of the local cover at each `v ∈ S` with right
translation through `j_v`, and for `e` with trivial coordinate at `v`, the Whittaker coefficient
`W_ψ(T(x · y))(e)` for `x` in the Whittaker subgroup at `v` is `ψ_v(x) · W_ψ(T y)(e)`, where
`ψ_v = kpFiniteLocalAdditiveCharacter Ψ hdiag v` is the component at `v` of `ψ`. -/
theorem borelWhittakerCoefficient_kpRealizationTensorRep [CompactSpace (AdeleQuotient K)]
    {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {S : Finset (HeightOneSpectrum (𝓞 K))}
    (R : ∀ w : S, KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω w)
    (Ψ : UnitaryAdditiveCharacter (Adeles K)) (hdiag : ∀ k : K, Ψ (diagonal K k) = 1)
    (T : KPRealizationTensorSpace R →ₗ[ℂ] ((D₀).cocycle.Extension → ℂ))
    (hT : letI := (D₀).adelicTopology
      ∀ y, T y ∈ continuousRationalInvariantFunctions σ)
    (hTint : ∀ (v : S) (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
      (y : KPRealizationTensorSpace R),
      T (kpRealizationTensorRep R v g y) = Whittaker.rightTranslation ℂ (D₀).cocycle.Extension
        (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g) (T y))
    (e : (D₀).cocycle.Extension) (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ S)
    (he : (D₀).placeCoordinate (.inl v) e = 1)
    (x : kpWhittakerSubgroup (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
      (R ⟨v, hv⟩).Dv (kpFinitePlace_natCast_ne_zero v))
    (y : KPRealizationTensorSpace R) :
    letI := (D₀).adelicTopology
    borelWhittakerCoefficient 𝒰 Ψ.toAddChar (T (kpRealizationTensorRep R ⟨v, hv⟩ x.val y)) e =
      (kpWhittakerCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
        (R ⟨v, hv⟩).Dv (kpFinitePlace_natCast_ne_zero v)
          (kpFiniteLocalAdditiveCharacter Ψ hdiag v) x : ℂ) *
        borelWhittakerCoefficient 𝒰 Ψ.toAddChar (T y) e := by
  classical
  let := (D₀).adelicTopology
  have := (D₀).adelic_isTopologicalGroup hOpen
  obtain ⟨Lft, hLc, hL, hLrat⟩ := exists_continuous_compatibleBorelLift D₀ hOpen hπ hA σ hσ
  obtain ⟨ν, hν⟩ := exists_isCovolumeOneAdeleHaar K
  obtain ⟨q, hq, hχq⟩ := finitePlace_lift_and_character hζ c hc ρ hJ s hs hOpen hπ σ hσ v Ψ hdiag
    (R ⟨v, hv⟩).Dv Lft hL x
  have hcomm' : e * jᵥ x.val = jᵥ x.val * e :=
    RestrictedProductCocycleData.mul_localEmbedding_comm_of_placeCoordinate_eq_one D₀ he
      ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).symm x.val)
  rw [borelWhittakerCoefficient_eq_borelWhittakerDomainIntegral 𝒰 Lft hLc hL hLrat Ψ.toAddChar
      Ψ.continuous_toFun hdiag (hT (kpRealizationTensorRep R ⟨v, hv⟩ x.val y)) ν hν e,
    borelWhittakerCoefficient_eq_borelWhittakerDomainIntegral 𝒰 Lft hLc hL hLrat Ψ.toAddChar
      Ψ.continuous_toFun hdiag (hT y) ν hν e,
    hTint ⟨v, hv⟩ x.val y, whittakerDomainIntegral_rightTranslation, hcomm', ← hq, ← hχq]
  exact whittakerDomainIntegral_lift_mul Lft Ψ.toAddChar hdiag ν hν (T y)
    (fun p e' => by rw [hLrat]; exact (hT y).2 _ e') q e

end Cover

end Langlands.KazhdanPatterson
