import Langlands.Covering.KazhdanPatterson.KPFiniteIntegralTransport
import Langlands.Covering.KazhdanPatterson.KPLocalLongSpherical
import Langlands.Covering.KazhdanPatterson.KPExceptionalLocalComponentProof

/-! # Finite-place level and power coroots in local spherical coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField IsDedekindDomain Langlands.GeneralLinear KTheory ValuativeRel
open Langlands.Covering.GenuineAutomorphic (permGL_eq_permutation)
open GlobalClassFieldTheory.Reciprocity
open GeneralLinear.Iwasawa (diagonalUnits)
open Matrix (SpecialLinearGroup)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open scoped Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {m : ℕ} (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K, Subgroup (SpecialLinearGroup (Fin (m + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (m + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (m + 1 + 1))
    (a b : (placeCompletion K v)ˣ), ρ v (typeASteinbergDefect α a b) =
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (v : HeightOneSpectrum (𝓞 K))

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "hnv" => kpFinitePlace_natCast_ne_zero (n := n) v

set_option hygiene false in
local notation "e" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "H" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v

set_option hygiene false in
local notation "hAv" => kpFinitePlace_rootsOfUnity_pow (n := n) v

omit [NeZero n] in
private theorem kpFinitePlace_tameLinearLevel_eq
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) :
    adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces n)
        (m + 1) (.inl v) =
      GeneralLinearGroup.integralSubgroup (Fin (m + 1)) (FML.ringOfIntegers Fv) := by
  simp only [adelicTameLinearLevel, hv, ite_true]
  have hnorm (x : Fv) : x ∈ FML.ringOfIntegers Fv ↔ ‖x‖ ≤ 1 := by
    change valuation Fv x ≤ 1 ↔ ‖x‖ ≤ 1
    rw [← (valuation Fv).map_one, ← Valuation.vle_iff_le (valuation Fv),
      finitePlaceCompletion_vle_iff v, norm_one]
  have hr : kpNumberFieldIntegralRings (K := K) (.inl v) = FML.ringOfIntegers Fv := by
    apply SetLike.ext
    intro x
    exact (mem_kpNumberFieldIntegralRings_iff_norm v x).trans (hnorm x).symm
  exact congrArg (fun O : Subring Fv => GeneralLinearGroup.integralSubgroup (Fin (m + 1)) O) hr

set_option maxHeartbeats 450000 in
/-- The finite-place cover equivalence identifies the full lifted adelic level with the
normalized local integral level at a tame place. -/
theorem kpFinitePlaceCoverEquiv_map_liftedLevel
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (Dv : LocalSplitData (projection σv)) (hDv : IsKPNormalizedIntegralSplitData σv Dv hnv)
    (hLift : ∀ k : Dv.base, Dv.lift k = e (sectionMap ((D₀).localCocycle (.inl v)) k.val)) :
    ((D₀).liftedLevel (.inl v)).map (e).toMonoidHom = Dv.lift.range := by
  have hbase := (kpFinitePlace_tameLinearLevel_eq (m := m) v hv).trans hDv.1.symm
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hx₁, hx₂⟩ := ((D₀).mem_liftedLevel_iff (.inl v) x).mp hx
    let k : Dv.base := ⟨x.right, hbase.le hx₂⟩
    exact ⟨k, (hLift k).trans (congrArg (e) (NormalizedTwoCocycle.Extension.ext hx₁.symm rfl))⟩
  · rintro _ ⟨k, rfl⟩
    refine ⟨sectionMap ((D₀).localCocycle (.inl v)) k.val, ?_, (hLift k).symm⟩
    exact ((D₀).mem_liftedLevel_iff (.inl v) _).mpr ⟨rfl, hbase.ge k.property⟩

/-- In the normalized integral coordinates the transported longest Weyl lift belongs
to the lifted integral subgroup. -/
theorem kpFinitePlaceLongWeylLift_mem_normalizedIntegralLevel
    (Dv : LocalSplitData (projection σv)) (hDv : IsKPNormalizedIntegralSplitData σv Dv hnv)
    (hLift : ∀ k : Dv.base, Dv.lift k = e (sectionMap ((D₀).localCocycle (.inl v)) k.val)) :
    kpFinitePlaceLongWeylLift hζ c hc ρ hJ s hs v ∈ Dv.lift.range := by
  let w : Equiv.Perm (Fin (m + 1)) := Fin.revPerm
  have hm (p : Equiv.Perm (Fin (m + 1))) (i j : Fin (m + 1)) :
      permutation (m + 1) Fv p i j ∈ FML.ringOfIntegers Fv := by
    rw [permutation_entry]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  let k : Dv.base := ⟨GroupScheme.GeneralLinear.permGL Fv w, by
    change _ ∈ Dv.base.toSubgroup
    rw [hDv.1, permGL_eq_permutation w, GeneralLinearGroup.mem_integralSubgroup, permutation_inv]
    exact ⟨hm w, hm w⁻¹⟩⟩
  exact ⟨k, hLift k⟩

private theorem kpFinitePlaceHilbertPairing_inverse_skew (a b : Fvˣ) :
    (H)⁻¹ a b * (H)⁻¹ b a = 1 := by
  simp only [MonoidHom.inv_apply, kpFinitePlaceHilbertPairing_swap hζ v a b,
    inv_inv, inv_mul_cancel]

include hcoeff in
/-- In the finite-place local cocycle the diagonal restriction is the KP torus pairing. -/
theorem kpFinitePlaceLocalCocycle_diagonal (t u : Fin (m + 1) → Fvˣ) :
    σv (diagonalUnits t, diagonalUnits u) = torusPairing H c t u :=
  steinbergKPCocycle_diagonal (F := Fv) (hc (.inl v)) (kpFinitePlaceKernelCharacter hζ v ρ)
    n hnv hAv H c
    (fun k => WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff (TypeARoot.simple k))
    (kpFinitePlaceHilbertPairing_inverse_skew hζ v) t u

section SphericalVector

set_option maxRecDepth 1024

variable (Dv : LocalSplitData (projection σv))
  (hDv : IsKPNormalizedIntegralSplitData σv Dv hnv)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fv)}
  (P : KPPrincipalSeriesCharacter σv Dv ε) (hP : P.IsCanonicalTame σv Dv c)

include hcoeff hDv hP in
private theorem exists_kpFinitePlaceNormalizedSphericalVector :
    letI := Dv.topology
    ∃ f : fixedVectors (P.principalSeries hnv).obj.representation Dv.lift.range,
      P.scalarValue hnv f.val 1 = 1 :=
  (KPPrincipalSeriesCharacter.existsUnique_scalarValue_eq_one σv Dv hnv H c hAv
    (kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v)
    (kpFinitePlaceHilbertPairing_swap hζ v) (Nat.zero_lt_succ m) hDv P hP).exists

include hcoeff hDv hP in
/-- The integral-level fixed vector with value one at the identity, for the canonical
tame inducing datum in finite-place coordinates. -/
noncomputable def kpFinitePlaceNormalizedSphericalVector :
    letI := Dv.topology
    fixedVectors (P.principalSeries hnv).obj.representation Dv.lift.range :=
  (exists_kpFinitePlaceNormalizedSphericalVector hζ c hc ρ hcoeff v Dv hDv P hP).choose

set_option maxHeartbeats 800000 in
include hcoeff hDv hP in
theorem kpFinitePlaceNormalizedSphericalVector_scalarValue_one :
    letI := Dv.topology
    let f : fixedVectors (P.principalSeries hnv).obj.representation Dv.lift.range :=
      kpFinitePlaceNormalizedSphericalVector hζ c hc ρ hcoeff v Dv hDv P hP
    P.scalarValue hnv f.val 1 = 1 :=
  (exists_kpFinitePlaceNormalizedSphericalVector hζ c hc ρ hcoeff v Dv hDv P hP).choose_spec

end SphericalVector

set_option maxRecDepth 1024 in
include hcoeff in
private theorem localCorootLift_finitePlace_power {i j : Fin (m + 1)} (hij : i ≠ j) (a : Fvˣ) :
    kpLocalCorootLift σv n hij (a ^ n) = sectionMap σv (diagonalUnits (kpRootDiagonal i j a ^ n)) := by
  let ψ := kpFinitePlaceKernelCharacter hζ v ρ
  let s₀ : (⊥ : Subgroup (SpecialLinearGroup (Fin (m + 1 + 1)) Fv)) →*
      (steinbergPushoutCocycle (F := Fv) (hc (.inl v)) ψ).Extension := 1
  have hp := kpLevelNormalizedBruhatEquiv_powerCoroot (F := Fv) (hc (.inl v)) ψ s₀ hnv hAv H c
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff)
    (kpFinitePlaceHilbertPairing_inverse_skew hζ v) hij a
  exact (kpLevelNormalizedBruhatEquiv_coroot (F := Fv) (hc (.inl v)) ψ s₀ hnv hAv H c
    hij (a ^ n)).symm.trans hp

include hcoeff in
private theorem localBruhatEquiv_symm_corootSection {i j : Fin (m + 1)} (hij : i ≠ j) (a : Fvˣ) :
    (WeilHilbertSymbol.kpNumberFieldLocalBruhatEquiv hζ c hc ρ hJ s hs (.inl v)).symm
        (sectionMap (WeilHilbertSymbol.kpNumberFieldLocalBruhatCocycle hζ c hc ρ (.inl v))
          (diagonalUnits (kpRootDiagonal i j a ^ n))) =
      kpLocalCorootLift ((D₀).localCocycle (.inl v)) n hij (a ^ n) := by
  let H₀ : Fvˣ →* Fvˣ →* rootsOfUnity n K :=
    WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (.inl v)
  have hskew (x y : Fvˣ) : H₀⁻¹ x y * H₀⁻¹ y x = 1 := by
    change (H₀ x y)⁻¹ * (H₀ y x)⁻¹ = 1
    let φ := kpFinitePlaceCoefficientEquiv hζ v
    apply φ.injective
    rw [map_mul φ, map_one φ, map_inv φ, map_inv φ]
    have hxy : φ (H₀ x y) = H x y :=
      (WeilHilbertSymbol.kpNumberFieldPlacePairing_finite hζ v x y).symm
    have hyx : φ (H₀ y x) = H y x :=
      (WeilHilbertSymbol.kpNumberFieldPlacePairing_finite hζ v y x).symm
    rw [hxy, hyx]
    exact kpFinitePlaceHilbertPairing_inverse_skew hζ v x y
  let e₀ := WeilHilbertSymbol.kpNumberFieldLocalBruhatEquiv hζ c hc ρ hJ s hs (.inl v)
  have hA (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  apply e₀.injective
  rw [MulEquiv.apply_symm_apply]
  exact (kpLevelNormalizedBruhatEquiv_powerCoroot (F := Fv) (hc (.inl v)) (ρ (.inl v))
    (s (.inl v)) hnv hA H₀ c (hcoeff (.inl v)) hskew hij a).symm

set_option maxHeartbeats 450000 in
include hcoeff in
/-- The powered coroot in the local Bruhat section, inserted at the finite place,
is the adelic power coroot of the corresponding single-place idele. -/
theorem kpAdelicPowerCoroot_placeIdeleInclusion_finite {i j : Fin (m + 1)} (hij : i ≠ j) (a : Fvˣ) :
    (kpAdelicPowerCoroot D₀ c hij (kpPlaceIdeleInclusion (.inl v) a)).val =
      (D₀).localEmbedding (.inl v) ((e).symm (sectionMap σv (diagonalUnits (kpRootDiagonal i j a ^ n)))) := by
  refine (WeilHilbertSymbol.kpAdelicPowerCoroot_placeIdeleInclusion hζ c hc ρ hJ s hs hcoeff
    (.inl v) hij a).trans (congrArg ((D₀).localEmbedding (.inl v)) ?_)
  refine (localBruhatEquiv_symm_corootSection hζ c hc ρ hJ s hs hcoeff v hij a).trans ?_
  apply (e).injective
  rw [MulEquiv.apply_symm_apply]
  have h := map_kpLocalCorootLift (n := n) (F := Fv) (e).toMonoidHom
    (WeilHilbertSymbol.kpFinitePlaceCoverEquiv_right hζ v c hc ρ hJ s hs) hAv hij (a ^ n)
  exact h.trans (localCorootLift_finitePlace_power hζ c hc ρ hcoeff v hij a)

end Langlands.KazhdanPatterson
