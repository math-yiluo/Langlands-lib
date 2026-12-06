import Langlands.Shimura.PEL.HarrisSignatureTorusWeyl
import Langlands.Shimura.Unitary.SignatureUnitaryCentralCoverTopology

/-! # The scalar cover of the Harris signature product -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

open MeasureTheory

variable (n : ℕ) {I : Type*} [DecidableEq I] (d : I)

/-- The product of determinant-one unitary groups at the Harris signatures. -/
abbrev HarrisDetOneProduct :=
  ∀ i : I, signatureDetOne n (harrisPositiveRank n d i)

local notation "S" => HarrisDetOneProduct n d
set_option quotPrecheck false in
local notation "G" => (harrisArchimedeanInvolution n I d).unitary
local notation "rankAt" i => harrisPositiveRank n d i
local notation "factorCover" i => signatureUnitaryCentralCover n (rankAt i)

private def harrisCentralCoverComponents :
    ((I → Circle) × S) ≃ₜ (∀ i : I, Circle × signatureDetOne n (rankAt i)) where
  toFun p i := (p.1 i, p.2 i)
  invFun x := (fun i => (x i).1, fun i => (x i).2)
  left_inv _ := Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
  right_inv _ := funext fun _ => Prod.ext rfl rfl
  continuous_toFun := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
  continuous_invFun :=
    (continuous_pi fun i => continuous_fst.comp (continuous_apply i)).prodMk
      (continuous_pi fun i => continuous_snd.comp (continuous_apply i))

/-- The product of the scalar-circle covers, expressed in Harris matrix coordinates. -/
def harrisSignatureCentralCover : ((I → Circle) × S) →* G :=
  (harrisSignatureProductEquiv n d).symm.toMonoidHom.comp
    { toFun := fun p i => (factorCover i) (p.1 i, p.2 i)
      map_one' := funext fun i => map_one (factorCover i)
      map_mul' := fun p q => funext fun i =>
        map_mul (factorCover i) (p.1 i, p.2 i) (q.1 i, q.2 i) }

@[simp] theorem harrisSignatureCentralCover_component (p : (I → Circle) × S) (i : I) :
    harrisSignatureProductEquiv n d (harrisSignatureCentralCover n d p) i =
      (factorCover i) (p.1 i, p.2 i) :=
  congrFun ((harrisSignatureProductEquiv n d).apply_symm_apply _) i

theorem isProperMap_harrisSignatureCentralCover :
    IsProperMap (harrisSignatureCentralCover n d) :=
  (harrisSignatureProductEquiv n d).symm.toHomeomorph.isProperMap.comp
    ((IsProperMap.pi_map fun i : I => isProperMap_signatureUnitaryCentralCover (rankAt i)).comp
      (harrisCentralCoverComponents n d).isProperMap)

theorem isOpenQuotientMap_harrisSignatureCentralCover (hn : 0 < n) :
    IsOpenQuotientMap (harrisSignatureCentralCover n d) :=
  (harrisSignatureProductEquiv n d).symm.toHomeomorph.isOpenQuotientMap.comp
    ((IsOpenQuotientMap.piMap fun i : I =>
      isOpenQuotientMap_signatureUnitaryCentralCover (rankAt i) hn).comp
        (harrisCentralCoverComponents n d).isOpenQuotientMap)

/-- The scalar circles included in the Harris group. -/
def harrisSignatureCircleScalar : (I → Circle) →* G :=
  (harrisSignatureCentralCover n d).comp (MonoidHom.inl _ _)

/-- The product of the determinant-one unitary groups included in the Harris group. -/
def harrisSignatureDetOneProductInclusion : S →* G :=
  (harrisSignatureCentralCover n d).comp (MonoidHom.inr _ _)

@[simp] theorem harrisSignatureCircleScalar_component (z : I → Circle) (i : I) :
    harrisSignatureProductEquiv n d (harrisSignatureCircleScalar n d z) i =
      signatureCircleScalar n (rankAt i) (z i) := by
  change harrisSignatureProductEquiv n d (harrisSignatureCentralCover n d (z, 1)) i = _
  simp

@[simp] theorem harrisSignatureDetOneProductInclusion_component (s : S) (i : I) :
    harrisSignatureProductEquiv n d (harrisSignatureDetOneProductInclusion n d s) i =
      (s i).val := by
  change harrisSignatureProductEquiv n d (harrisSignatureCentralCover n d (1, s)) i = _
  simp

theorem continuous_harrisSignatureCircleScalar :
    Continuous (harrisSignatureCircleScalar n d) :=
  (isProperMap_harrisSignatureCentralCover n d).continuous.comp
    (continuous_id.prodMk continuous_const)

theorem continuous_harrisSignatureDetOneProductInclusion :
    Continuous (harrisSignatureDetOneProductInclusion n d) :=
  (isProperMap_harrisSignatureCentralCover n d).continuous.comp
    (continuous_const.prodMk continuous_id)

theorem harrisSignatureDetOneProductInclusion_injective :
    Function.Injective (harrisSignatureDetOneProductInclusion n d) := by
  intro s t h
  funext i
  apply Subtype.ext
  simpa only [harrisSignatureDetOneProductInclusion_component] using
    congrArg (fun g : G => harrisSignatureProductEquiv n d g i) h

theorem harrisSignatureCircleScalar_commute (z : I → Circle) (g : G) :
    Commute (harrisSignatureCircleScalar n d z) g := by
  apply (harrisSignatureProductEquiv n d).injective
  funext i
  simp only [map_mul, Pi.mul_apply, harrisSignatureCircleScalar_component]
  exact signatureCircleScalar_commute n (rankAt i) (z i) _

theorem harrisSignatureCentralCover_eq_mul (z : I → Circle) (s : S) :
    harrisSignatureCentralCover n d (z, s) =
      harrisSignatureCircleScalar n d z * harrisSignatureDetOneProductInclusion n d s := by
  change _ = harrisSignatureCentralCover n d (z, 1) * harrisSignatureCentralCover n d (1, s)
  rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

/-- A tuple of scalar roots of unity included in the determinant-one product. -/
def harrisSignatureDetOneScalar (z : I → Circle) (hz : ∀ i, z i ^ n = 1) : S :=
  fun i => signatureDetOneScalar n (rankAt i) (z i) (hz i)

theorem harrisSignatureDetOneProductInclusion_scalar (z : I → Circle) (hz : ∀ i, z i ^ n = 1) :
    harrisSignatureDetOneProductInclusion n d (harrisSignatureDetOneScalar n d z hz) =
      harrisSignatureCircleScalar n d z := by
  apply (harrisSignatureProductEquiv n d).injective
  funext i
  rw [harrisSignatureDetOneProductInclusion_component, harrisSignatureCircleScalar_component]
  rfl

/-- The cover kernel consists of scalar roots paired with their inverses. -/
theorem mem_harrisSignatureCentralCover_ker_iff (z : I → Circle) (s : S) :
    (z, s) ∈ (harrisSignatureCentralCover n d).ker ↔
      ∃ hz : ∀ i, z i ^ n = 1, s = (harrisSignatureDetOneScalar n d z hz)⁻¹ := by
  constructor
  · intro h
    have hc (i : I) : (z i, s i) ∈ (factorCover i).ker := by
      apply MonoidHom.mem_ker.mpr
      have h' := (MonoidHom.mem_ker.mp h)
      rw [← harrisSignatureCentralCover_component n d (z, s) i, h', map_one, Pi.one_apply]
    have hw (i : I) := (mem_signatureUnitaryCentralCover_ker_iff n (rankAt i) (z i) (s i)).mp (hc i)
    refine ⟨fun i => (hw i).1, funext fun i => Subtype.ext ?_⟩
    change (s i).val = (signatureCircleScalar n (rankAt i) (z i))⁻¹
    rw [← map_inv]
    exact (hw i).2
  · rintro ⟨hz, rfl⟩
    rw [MonoidHom.mem_ker, harrisSignatureCentralCover_eq_mul, map_inv,
      harrisSignatureDetOneProductInclusion_scalar, mul_inv_cancel]

/-- A pair of commuting actions descends through the product scalar cover precisely when it
agrees on the scalar roots of unity. -/
theorem existsUnique_harrisSignatureCentralCover_action_iff {M : Type*} [Monoid M] (hn : 0 < n)
    (χ : (I → Circle) →* M) (π : S →* M) (hcomm : ∀ z s, Commute (χ z) (π s)) :
    (∃! ρ : G →* M, ρ.comp (harrisSignatureCentralCover n d) = χ.noncommCoprod π hcomm) ↔
      ∀ z (hz : ∀ i, z i ^ n = 1), χ z = π (harrisSignatureDetOneScalar n d z hz) := by
  let cover := harrisSignatureCentralCover n d
  let f := χ.noncommCoprod π hcomm
  constructor
  · rintro ⟨ρ, hρ, _⟩ z hz
    have h₁ : ρ (harrisSignatureCircleScalar n d z) = χ z := by
      change ρ (harrisSignatureCentralCover n d (z, 1)) = χ z
      simpa only [MonoidHom.comp_apply, MonoidHom.noncommCoprod_apply, map_one, mul_one] using
        DFunLike.congr_fun hρ (z, 1)
    have h₂ : ρ (harrisSignatureDetOneProductInclusion n d
        (harrisSignatureDetOneScalar n d z hz)) = π (harrisSignatureDetOneScalar n d z hz) := by
      change ρ (harrisSignatureCentralCover n d (1, harrisSignatureDetOneScalar n d z hz)) =
        π (harrisSignatureDetOneScalar n d z hz)
      simpa only [MonoidHom.comp_apply, MonoidHom.noncommCoprod_apply, map_one, one_mul] using
        DFunLike.congr_fun hρ (1, harrisSignatureDetOneScalar n d z hz)
    rw [harrisSignatureDetOneProductInclusion_scalar, h₁] at h₂
    exact h₂
  · intro hmatch
    have hker : cover.ker ≤ f.ker := by
      rintro ⟨z, s⟩ h
      obtain ⟨hz, rfl⟩ := (mem_harrisSignatureCentralCover_ker_iff n d z s).mp h
      change χ z * π (harrisSignatureDetOneScalar n d z hz)⁻¹ = 1
      rw [hmatch z hz, ← map_mul, mul_inv_cancel, map_one]
    have hsurj := (isOpenQuotientMap_harrisSignatureCentralCover n d hn).surjective
    let e := QuotientGroup.liftEquiv cover.ker hsurj rfl
    refine ⟨(QuotientGroup.lift cover.ker f hker).comp e.symm.toMonoidHom, ?_, ?_⟩
    · ext x
      have he : e (QuotientGroup.mk x) = cover x := rfl
      change QuotientGroup.lift cover.ker f hker (e.symm (cover x)) = f x
      rw [← he, MulEquiv.symm_apply_apply, QuotientGroup.lift_mk']
    · intro ρ hρ
      ext g
      obtain ⟨x, rfl⟩ := hsurj g
      have he : e (QuotientGroup.mk x) = cover x := rfl
      change ρ (cover x) = QuotientGroup.lift cover.ker f hker (e.symm (cover x))
      rw [← he, MulEquiv.symm_apply_apply, QuotientGroup.lift_mk']
      exact DFunLike.congr_fun hρ x

section Haar

variable [mCover : MeasurableSpace ((I → Circle) × HarrisDetOneProduct n d)]
  [BorelSpace ((I → Circle) × HarrisDetOneProduct n d)]
  [mGroup : MeasurableSpace ↥(harrisArchimedeanInvolution n I d).unitary]
  [BorelSpace ↥(harrisArchimedeanInvolution n I d).unitary]

include mCover mGroup

/-- In positive dimension Haar measure pushes forward to Haar measure under the product cover. -/
theorem isHaarMeasure_map_harrisSignatureCentralCover (hn : 0 < n)
    (μ : Measure ((I → Circle) × S)) [μ.IsHaarMeasure] :
    (μ.map (harrisSignatureCentralCover n d)).IsHaarMeasure := by
  have hp := isProperMap_harrisSignatureCentralCover n d
  refine Measure.isHaarMeasure_map μ (harrisSignatureCentralCover n d) hp.continuous
    (isOpenQuotientMap_harrisSignatureCentralCover n d hn).surjective ?_
  refine Filter.hasBasis_cocompact.tendsto_right_iff.mpr fun K hK => ?_
  exact (hp.isCompact_preimage hK).compl_mem_cocompact

end Haar

end Langlands.Shimura.KottwitzReal
