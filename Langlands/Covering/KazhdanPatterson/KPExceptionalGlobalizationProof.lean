import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationFinitePlace
import Langlands.Global.Arithmetic.LocalCharacterHeckeExtension

/-! # Globalization of exceptional local central characters -/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.KazhdanPatterson

open Filter NumberField Langlands.Global KTheory IsDedekindDomain
open GeneralLinear (BlockShape)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open GlobalClassFieldTheory.Reciprocity

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

namespace WeilHilbertSymbol

section Main

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (KTheory.placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (KTheory.placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (KTheory.placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (KTheory.placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (KTheory.placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection r K))

set_option hygiene false in
local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]

-- The many identifications of the completion at `v` with `placeCompletion K (.inl v)` make the
-- elaboration of this proof slow.
set_option maxHeartbeats 4000000 in
/-- The globalization property for the number field covers of Kazhdan and Patterson, under the
hypotheses of `KPExceptionalGlobalizationStatement`. -/
theorem kpExceptionalGlobalizationProperties
    (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε) :
    KPExceptionalGlobalizationProperties hζ c hc ρ hJ s hs
      (kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor) ε hε := by
  classical
  intro v Dv hhom P hσv hexc
  obtain ⟨ω₀, l₀, hω₀, hl₀, hexc₀⟩ :=
    exists_kpExceptionalBaseCharacter hc ρ hJ s hs hcoeff hTor hOpen hπ ε
  let χ₀ := ω₀.comp (kpFinitePlaceCenterToAdelic hζ v c hc ρ hJ s hs hσv)
  have hχ₀ : IsKPExceptionalCharacter (kpFinitePlaceLocalCocycle hζ v c hc ρ)
      (kpFinitePlaceHilbertPairing hζ v) c (kpFinitePlace_rootsOfUnity_pow v) hσv χ₀ :=
    kpExceptionalLocalComponent K n hζ r c hc ρ J hJ s hs hcoeff ω₀ hexc₀ v χ₀
      (fun z hz => rfl) hσv
  let ξ := P.centralCharacter * χ₀⁻¹
  have hξc : letI := Dv.topology; Continuous ξ := by
    let _ := Dv.topology
    have hP : Continuous P.centralCharacter :=
      P.continuous_character.comp (continuous_subtype_val.subtype_mk _)
    have hχ : Continuous χ₀ := by
      let _ := (D₀).adelicTopology
      exact hω₀.1.comp
        (continuous_kpFinitePlaceCenterToAdelic hζ v c hc ρ hJ s hs hσv hOpen Dv hhom)
    exact hP.mul hχ.inv
  have hgen : ∀ z : Subgroup.center (leviPreimage (BlockShape.singletons r)
      (kpFinitePlaceLocalCocycle hζ v c hc ρ)),
      ((z : leviPreimage (BlockShape.singletons r) (kpFinitePlaceLocalCocycle hζ v c hc ρ)) :
        (kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension).right = 1 → ξ z = 1 := by
    intro z hz
    obtain ⟨b, hx⟩ : ∃ b, ((z : leviPreimage (BlockShape.singletons r)
        (kpFinitePlaceLocalCocycle hζ v c hc ρ)) :
          (kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension) =
        inl (kpFinitePlaceLocalCocycle hζ v c hc ρ) b :=
      ⟨_, NormalizedTwoCocycle.Extension.ext rfl hz⟩
    have h1 : P.centralCharacter z = (kpFinitePlaceCoefficientCharacter hζ v ε hε).val b := by
      rw [← P.coefficient b]
      exact congrArg P.character (Subtype.ext (Subtype.ext hx))
    have h2 : χ₀ z = ε ((kpFinitePlaceCoefficientEquiv hζ v).symm b) := by
      rw [← hω₀.2.1]
      change ω₀ (kpFinitePlaceCenterToAdelic hζ v c hc ρ hJ s hs hσv z) = _
      congr 1
      apply Subtype.ext
      rw [kpFinitePlaceCenterToAdelic_coe, hx, kpFinitePlaceAdelicEmbedding_inl]
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, h1, h2, mul_inv_eq_one]
    rfl
  have hroot : ∀ i j : Fin r, i.val + 1 = j.val →
      kpRootPowerCharacter (kpFinitePlaceLocalCocycle hζ v c hc ρ)
        (kpFinitePlaceHilbertPairing hζ v) c n (kpFinitePlace_rootsOfUnity_pow v) hσv ξ i j =
          1 := by
    intro i j hij
    have h1 := hexc i j hij
    have h2 := hχ₀ i j hij
    unfold kpRootPowerCharacter at h1 h2 ⊢
    change (P.centralCharacter * χ₀⁻¹).comp _ = 1
    rw [MonoidHom.mul_comp, MonoidHom.inv_comp, h1, h2, mul_inv_cancel]
  obtain ⟨ψ, hψ⟩ := exists_continuous_character_comp_kpTorusCenterDeterminant
    (kpFinitePlaceLocalCocycle hζ v c hc ρ) (kpFinitePlaceHilbertPairing hζ v) c
    (kpFinitePlace_rootsOfUnity_pow v) hσv (KazhdanPatterson.kpFinitePlaceHilbertPairing_swap hζ v)
    (kpFinitePlaceHilbertPairing_radical hζ v) Dv (kpFinitePlace_natCast_ne_zero v) ξ hξc hgen
    hroot
  obtain ⟨Ψ, a, hΨψ, hΨ⟩ := exists_heckeCharacter_finiteComponent_eq v
    (ψ.comp (ContinuousMonoidHom.toContinuousMonoidHom
      (finitePlaceCompletionUnitsContinuousMulEquiv v).symm))
  have hΨv : ∀ y, Ψ.onIdeles (kpPlaceIdeleInclusion (K := K) (.inl v) y) = ψ y := by
    intro y
    rw [heckeCharacter_onIdeles_kpPlaceIdeleInclusion_inl, hΨψ]
    exact congrArg ψ (ContinuousMulEquiv.symm_apply_apply _ y)
  refine ⟨kpPowerCenterDeterminantTwist D₀ c Ψ ω₀, fun i => l₀ i + a,
    hω₀.determinantTwist D₀ c hOpen hπ
      (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor) Ψ,
    hl₀.determinantTwist D₀ c hΨ, hexc₀.determinantTwist D₀ c Ψ, ?_⟩
  intro z hz
  have hdet := kpPowerCenterDeterminant_kpFinitePlaceCenterToAdelic hζ v c hc ρ hJ s hs hσv z
  change P.centralCharacter z = ω₀ (kpFinitePlaceCenterToAdelic hζ v c hc ρ hJ s hs hσv z) *
    Ψ.onIdeles (kpPowerCenterDeterminant D₀ c
      (kpFinitePlaceCenterToAdelic hζ v c hc ρ hJ s hs hσv z))
  rw [(congrArg Ψ.onIdeles hdet).trans ((hΨv _).trans (hψ z))]
  change _ = χ₀ z * (P.centralCharacter z * (χ₀ z)⁻¹)
  rw [mul_comm, inv_mul_cancel_right]

end Main

end WeilHilbertSymbol

/-- **Globalization of exceptional central characters** for the number field covers of Kazhdan
and Patterson. -/
theorem kpExceptionalGlobalization : KPExceptionalGlobalizationStatement.{u} :=
  fun _ _ _ _ _ _ _ _ hc ρ _ hJ s hs hcoeff hTor _ _ hOpen hπ ε hε =>
    WeilHilbertSymbol.kpExceptionalGlobalizationProperties hc ρ hJ s hs hcoeff hTor hOpen hπ ε hε

end Langlands.KazhdanPatterson
