import Langlands.Covering.KazhdanPatterson.KPTraceAdelicTensor
import Langlands.Covering.KazhdanPatterson.KPTraceCompatibleCentre
import Langlands.Covering.KazhdanPatterson.KPTraceLinearCenter
import Langlands.Covering.KazhdanPatterson.KPTraceGoodDescent
import Langlands.Covering.KazhdanPatterson.KPTraceCoverData
import Langlands.Covering.KazhdanPatterson.KPFixedCentreLocalTrace

/-! # Central characters in local coordinates for restricted tensors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson

open Global TraceFormula KTheory GeneralLinear IsDedekindDomain NumberField
open AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open NormalizedTwoCocycle.Extension (inl)
open scoped NNReal Classical RestrictedProduct
attribute [local instance] trivialCoefficientAction
open private positiveUnitRoot from Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
local notation "V" => KTheory.NumberFieldPlace K
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n r
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces n) r
local notation "j" => single (MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv Q)) (linear_centre Q)

variable (n) in
theorem kpTrace_single_scalar (hr : 0 < r) (v : V) (a : (placeCompletion K v)ˣ) :
    (j v (scalarCenterContinuousEquiv hr a)).val = AdelicGL.scalar K r (kpPlaceIdeleInclusion v a) := by
  apply kpAdelicGL_ext
  intro w
  let : DecidableEq V := Classical.typeDecidableEq _
  change kpAdelicGLEval r w (Q (RestrictedProduct.mulSingle J v (scalar a))) = _
  rw [kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]
  let b := kpPlaceIdeleInclusion v a
  change _ = Matrix.GeneralLinearGroup.map (kpAdeleEval w) (Matrix.GeneralLinearGroup.scalar (Fin r) b)
  rw [Matrix.GeneralLinearGroup.map_scalar]
  by_cases hw : w = v
  · subst w
    rw [RestrictedProduct.mulSingle_eq_same]
    have he : Units.map (kpAdeleEval v).toMonoidHom b = a :=
      Units.ext (kpAdeleEval_kpPlaceIdeleInclusion_self v a)
    exact congrArg (Matrix.GeneralLinearGroup.scalar (Fin r)) he.symm
  · have he : Units.map (kpAdeleEval w).toMonoidHom b = 1 :=
      Units.ext (kpAdeleEval_kpPlaceIdeleInclusion_of_ne hw a)
    erw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw, he, map_one]

variable (n) in
theorem kpTrace_linear_restriction (hr : 0 < r) (χ : Ideles K →* ℂˣ)
    (hχ : ∀ t : ℝ≥0ˣ, χ (PositiveRealIdeles.full K t) = 1) (v : V) (a : (placeCompletion K v)ˣ) :
    restriction (MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv Q)) (linear_centre Q) (kpTraceNormSplit hr.ne').symm
      (kpTraceLinearCharacter hr χ) v (scalarCenterContinuousEquiv hr a) = χ (kpPlaceIdeleInclusion v a) := by
  let b := kpPlaceIdeleInclusion v a
  let t := positiveUnitRoot (Module.finrank ℚ K * r) (determinantNorm K r (AdelicGL.scalar K r b))
  let z := kpTraceCentreSnd (kpTraceNormSplit hr.ne').symm (j v (scalarCenterContinuousEquiv hr a))
  have he : AdelicGL.scalar K r ((PositiveRealIdeles.full K t)⁻¹ * b) = z.val.val := by
    change _ = ((kpTraceNormSplit hr.ne').symm (j v (scalarCenterContinuousEquiv hr a)).val).2.val
    rw [map_mul, map_inv, kpTrace_single_scalar n hr v]
    rfl
  change kpTraceLinearCharacter hr χ z = _
  rw [kpTraceLinearCharacter_apply hr χ _ he, map_mul, map_inv, hχ, inv_one, one_mul]

/-- A continuous central character trivial on the split factor descends to the second factor. -/
theorem kpTrace_descend_character {G P M : Type*} [Group G] [TopologicalSpace G]
    [CommGroup P] [TopologicalSpace P] [Group M] [TopologicalSpace M] (e : G ≃ₜ* P × M)
    (η : Subgroup.center G →* ℂˣ) (hc : Continuous η)
    (ht : ∀ z : Subgroup.center G, (e z.val).2 = 1 → η z = 1) :
    ∃ ψ : Subgroup.center M →* ℂˣ, Continuous ψ ∧ ∀ z, ψ (kpTraceCentreSnd e z) = η z := by
  let k := kpTraceSplitCentreEquiv e
  refine ⟨η.comp (k.toMonoidHom.comp (MonoidHom.inr _ _)),
    hc.comp (k.continuous.comp (continuous_const.prodMk continuous_id)),fun z => ?_⟩
  have ht' : η (k ((e z.val).1,1)) = 1 := ht _ (congrArg Prod.snd (e.apply_symm_apply ((e z.val).1,1)))
  change η (k (1,kpTraceCentreSnd e z)) = _
  rw [← one_mul (η _), ← ht', ← map_mul, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  exact congrArg η (k.apply_symm_apply z)

namespace RestrictedProductCocycleData

variable {ι : Type*} [Nonempty ι] {G : ι → Type*} [∀ i, Group (G i)]
  {U : ∀ i, Subgroup (G i)} {A : Type*} [CommGroup A] (D : RestrictedProductCocycleData U A)

theorem kpTrace_single_val [h : DecidableEq ι] (i : ι) (z : Subgroup.center (D.localCocycle i).Extension) :
    (single D.coverMap D.coverMap_mem_center_iff i z).val = D.localEmbedding i z.val := by
  rw [Subsingleton.elim h (Classical.typeDecidableEq ι)]
  rfl

end RestrictedProductCocycleData

namespace KPTraceCoverData

open WeilHilbertSymbol
variable {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : HeightOneSpectrum (𝓞 K))
local notation "D" => C.datum
local notation "E" => NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.cocycle D)
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "τ" => kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
set_option quotPrecheck false
local notation "ι₀" => single (D).coverMap (D).coverMap_mem_center_iff
/-- Include the twisted local centre in the adelic centre in product coordinates. -/
abbrev kpTraceTwistedCentre : Subgroup.center (T).Extension →* Subgroup.center E :=
  MonoidHom.comp (ι₀ (.inl v)) (Subgroup.centerCongr (τ).symm).toMonoidHom
local notation "ιᵥ" => C.kpTraceTwistedCentre v
local notation "L" => placeCentralPower hζ c C.hc C.ρ C.hJ C.s C.hs C.hcoeff

private theorem centerCongr_embedding {X Y Z U : Type*} [Group X] [Group Y] [Group Z] [Group U]
    (f : X ≃* Y) (g : Z ≃* Y) (i : X →* U) (k : Y →* U) (hk : ∀ y, k y = i (f.symm y))
    (z : Subgroup.center Z) :
    i (Subgroup.centerCongr (f.trans g.symm).symm z).val = (k.comp g.toMonoidHom) z.val :=
  (hk (g z.val)).symm

theorem kpTrace_twisted_single (z : Subgroup.center (T).Extension) :
    (ιᵥ z).val = kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs z.val := by
  rw [kpTraceTwistedCentre, MonoidHom.comp_apply, RestrictedProductCocycleData.kpTrace_single_val]
  exact centerCongr_embedding (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c C.hc C.ρ C.hJ C.s C.hs)
    (kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ) ((D).localEmbedding (.inl v))
    (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs)
    (kpFinitePlaceAdelicEmbedding_apply hζ c C.hc C.ρ C.hJ C.s C.hs v) z

theorem kpTrace_twisted_restriction (Ω : Subgroup.center E →* ℂˣ) :
    Ω.comp (ιᵥ) = kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v Ω := by
  apply MonoidHom.ext
  intro z
  exact congrArg Ω (Subtype.ext (C.kpTrace_twisted_single v z))

open Automorphic
local notation "Z" => Subgroup.center E
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "d" => kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r)
  (fun a => Subtype.ext a.property)
local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val

/-- The corrected scalar power conditions are precisely the place conditions for the
fixed-centre character. -/
theorem kpTrace_compatible_of_power (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ) :
    letI := C.topology
    letI := (D).adelicTopology
    (∀ a, ‖(χ a : ℂ)‖ = 1) → Continuous Ω → (∀ z, ‖(Ω z : ℂ)‖ = 1) →
    (∀ a, Ω ((D).kpTraceCoefficient a) = C.ε.val a) →
    (∀ z : Z, z.val ∈ kpAutomorphicSubgroup D C.rationalLift → Ω z = 1) →
    (∀ w a, Ω (L w a) = centralIdeleCharacter K χ (kpPlaceIdeleInclusion w a)) → Compat χ Ω := by
  intro hu hc ht hε hΓ hp
  refine ⟨hu,hc,ht,hε,hΓ,fun w a => ?_⟩
  have he : kpScalarPowerAtPlace hζ c C.hc C.ρ C.hJ C.s C.hs w a = (L w a).val := by
    cases w with
    | inl w => exact (placeCentralPower_finite hζ c C.hc C.ρ C.hJ C.s C.hs C.hcoeff w a).symm
    | inr w => exact (placeCentralPower_infinite hζ c C.hc C.ρ C.hJ C.s C.hs C.hcoeff w a).symm
  exact ⟨he.symm ▸ (L w a).property, (congrArg Ω (Subtype.ext he)).trans (hp w a)⟩

/-- A compatible character descends through the lifted split centre. In the twisted
finite coordinates its local tensor restrictions are the fixed-centre restrictions. -/
theorem exists_kpTrace_quotient_character (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    Compat χ Ω → ∃ ψ : Subgroup.center M →* ℂˣ, Continuous ψ ∧
      (∀ z, ψ (kpTraceCentreSnd d z) = Ω z) ∧
      (∀ a, ψ (kpTraceCentreSnd d ((D).kpTraceCoefficient a)) = C.ε.val a) ∧
      ∀ w : HeightOneSpectrum (𝓞 K),
        (restriction (D).coverMap (D).coverMap_mem_center_iff d ψ (.inl w)).comp
          (Subgroup.centerCongr (kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs w).symm).toMonoidHom =
        kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs w Ω := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  intro h
  obtain ⟨ψ,hc,hψ⟩ := kpTrace_descend_character d Ω h.2.1 (by
    intro z hz
    rw [kpTraceCoverSplit_apply] at hz
    exact h.2.2.2.2.1 z ((le_sup_left : kpSplitCentreLift D ≤ kpAutomorphicSubgroup D C.rationalLift)
      ((QuotientGroup.eq_one_iff z.val).mp hz)))
  refine ⟨ψ,hc,hψ,fun a => (hψ _).trans (h.2.2.2.1 a),fun w => ?_⟩
  rw [← C.kpTrace_twisted_restriction w Ω]
  apply MonoidHom.ext
  intro z
  exact hψ _

end KPTraceCoverData
end Langlands.KazhdanPatterson
