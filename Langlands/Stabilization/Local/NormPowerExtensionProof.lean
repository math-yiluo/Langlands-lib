import Langlands.Stabilization.Local.NormPowerExtension
import Langlands.Stabilization.Local.WeilExtensionProof
import Langlands.Global.HeckeNormPowerGaloisInvariance
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilTransferReduction

/-! # Globalizing the unramified splitting character -/

noncomputable section
namespace Langlands.Stabilization.Local.NormPowerExtension

open Langlands.Global Global.AdelicFunctoriality Global.CompletionPadic
open ClassFieldTheory.Global WeilLocalization WeilAbelianization WeilExtension
open scoped WithZero

universe u v w t

private theorem exponent {E : Type u} [Field E] [NumberField E] (v : FinitePlace E)
    (η : (FiniteCompletion E v)ˣ →ₜ* ℂˣ)
    (hu : ∀ a, a ∈ (Submonoid.ofClass (v.adicCompletionIntegers E)).units → η a = 1) :
    ∃ s : ℂ, (HeckeCharacter.normPower E s).finiteComponent v = η := by
  obtain ⟨b, hb⟩ := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective
    E v (WithZero.exp (1 : ℤ))
  have hbn : 1 < ‖b‖ := by
    apply (Valued.toNormedField.one_lt_norm_iff (Γ₀ := ℤᵐ⁰)).mpr
    rw [hb]
    exact WithZero.exp_lt_exp.mpr (by decide)
  let a := Units.mk0 b (norm_pos_iff.mp (lt_trans zero_lt_one hbn))
  have hlog : (Real.log ‖b‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos hbn))
  let s := Complex.log (η a) / Real.log ‖b‖
  refine ⟨s, HeckeCharacter.finiteComponent_ext_of_generator v _ η
    (HeckeCharacter.normPower_isUnramifiedAt E s v) hu a hb ?_⟩
  apply Units.ext
  rw [HeckeCharacter.normPower_finiteComponent]
  change Complex.exp (Complex.log (η a) / (Real.log ‖b‖ : ℂ) * (Real.log ‖b‖ : ℂ)) = _
  rw [div_mul_cancel₀ _ hlog, Complex.exp_log (η a).ne_zero]

private theorem invariant {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {I : Type t} (s : I → ℂ) (g : E ≃ₐ[F] E) (a : IdeleClasses E) :
    powers E s (ideleClassEquiv g.toRingEquiv a) = powers E s a :=
  funext fun i => DFunLike.congr_fun (HeckeCharacter.comap_normPower_algEquiv g (s i)) a

section Restriction

variable {c : FundamentalClass.ClassFamily.{u}} {F : Type u} [Field F] [NumberField F]
  {Ω : Type u} [Field Ω] [Algebra F Ω] {h : FundamentalClass.Restriction c}
  {S : WeilMapSystem c F Ω h} {E : FiniteGaloisIntermediateField F Ω} {p : FinitePlace F}
  {j : Weil.Local.localWeilGroup (padicField p) →ₜ* S.WeilGroup}
  {v : FinitePlacesAbove E p}
  {e : LocalFactor.RankOne.ReciprocityCandidate (towerPadicField p v.val)}
  {r : RelativeWeilGroup c F E}
  (hr : RelativeWeilGroup.IsLocalRelativeWeilMap p v.val e (S.conjLevelMap E r j))

include hr

private theorem lifts (k : ((projection S E).comp j.toMonoidHom).ker) :
    ∃ y, RelativeWeilGroup.completionWeilMap p v.val y = k.val := by
  change k.val ∈ (RelativeWeilGroup.completionWeilMap p v.val).toMonoidHom.range
  rw [← RelativeWeilGroup.ker_projection_comp_eq hr, MonoidHom.mem_ker]
  have hk : RelativeWeilGroup.projection c F E (S.toLevel E (j k.val)) = 1 := k.property
  change RelativeWeilGroup.projection c F E (S.conjLevelMap E r j k.val) = 1
  rw [WeilMapSystem.conjLevelMap_apply, map_mul, map_mul, hk, map_inv, mul_one, mul_inv_cancel]

private theorem local_powers {I : Type t} (s : I → ℂ)
    (k : ((projection S E).comp j.toMonoidHom).ker)
    (y : Weil.Local.localWeilGroup (towerPadicField p v.val))
    (hy : RelativeWeilGroup.completionWeilMap p v.val y = k.val) :
    powers E s (toClasses S E (onKernel (projection S E) j k)) =
      fun i => (HeckeCharacter.normPower E (s i)).finiteComponent v.val
        (LocalFactor.RankOne.reciprocityUnits (towerPadicField p v.val) e y)⁻¹ := by
  let a := LocalFactor.RankOne.reciprocityUnits (towerPadicField p v.val) e y
  have hc : ideleClassEquiv (RelativeWeilGroup.projection c F E r).toRingEquiv
      (toClasses S E (onKernel (projection S E) j k)) = finiteClassInclusion E v.val a⁻¹ := by
    apply RelativeWeilGroup.inclusion_injective c F E
    rw [← RelativeWeilGroup.conjugation, inclusion_toClasses, map_inv, map_inv]
    change S.conjLevelMap E r j k.val = _
    rw [← hy]
    exact hr.2.2 y
  rw [← invariant s (RelativeWeilGroup.projection c F E r), hc]
  rfl

end Restriction

theorem globalize : Statement.{u,v,w,t} := by
  intro c F _ _ Ω _ _ _ h S E p unique j hj v e r hr A _ _ _ B _ D x I φ hfixed hd
  constructor
  · rintro ⟨η, hu, hx⟩
    choose s hs using fun i => exponent v.val (η i) (hu i)
    refine ⟨s, ?_, (WeilExtension.extend S E p unique j hj D x (φ.comp (powers E s))).mp
      ⟨?_, fun a => hd (powers E s a), ?_⟩⟩
    · intro w a ha
      have h1 : powers E s (finiteClassInclusion E w a) = 1 :=
        funext fun i => HeckeCharacter.normPower_isUnramifiedAt E (s i) w a ha
      rw [h1, map_one]
    · intro g a
      change φ (powers E s (ideleClassEquiv g.toRingEquiv a)) = D.first g (φ (powers E s a))
      rw [invariant, hfixed]
    · apply ContinuousMonoidHom.ext
      intro k
      obtain ⟨y, hy⟩ := lifts hr k
      change φ (powers E s (toClasses S E (onKernel (projection S E) j k))) = character x k
      rw [local_powers hr s k y hy, hx y k hy]
      simp only [hs]
  · rintro ⟨s, _, hz⟩
    have hχ := ((WeilExtension.extend S E p unique j hj D x (φ.comp (powers E s))).mpr hz).2.2
    refine ⟨fun i => (HeckeCharacter.normPower E (s i)).finiteComponent v.val,
      fun i => HeckeCharacter.normPower_isUnramifiedAt E (s i) v.val, ?_⟩
    intro y k hy
    rw [← hχ]
    change φ (powers E s (toClasses S E (onKernel (projection S E) j k))) = _
    rw [local_powers hr s k y hy]

end Langlands.Stabilization.Local.NormPowerExtension
