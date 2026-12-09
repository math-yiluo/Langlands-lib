import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationGenuineCharacter
import Langlands.Covering.KazhdanPatterson.KPExceptionalLocalComponentProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationLocalRootPower
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationDeterminantCharacter
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationDeterminantTwist

/-! # The local cover at a finite place inside the adelic power center -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField Langlands.Global KTheory IsDedekindDomain
open GeneralLinear.BlockShape (singletons singletonLevi singletonLeviUnits)
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open NormalizedTwoCocycle.Extension (inl projection)
open GlobalClassFieldTheory.Reciprocity

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

open private map_mem_torusScalarPowerSubgroup from Langlands.Covering.KazhdanPatterson.KPAdelicLocalCenter

/-- The value of a Hecke character at the idele of a unit of the completion at a finite place `v`
is the value of its component at `v`. -/
theorem heckeCharacter_onIdeles_kpPlaceIdeleInclusion_inl {K : Type u} [Field K] [NumberField K]
    (Ψ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K))
    (y : (KTheory.placeCompletion K (.inl v))ˣ) :
    Ψ.onIdeles (kpPlaceIdeleInclusion (K := K) (.inl v) y) =
      Ψ.finiteComponent v (finitePlaceCompletionUnitsContinuousMulEquiv v y) :=
  (congrArg Ψ.onIdeles (kpPlaceIdeleInclusion_inl v y)).trans
    (congrArg (Ψ.finiteComponent v) (Units.ext rfl))

namespace WeilHilbertSymbol

section FinitePlace

variable (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K)) (c : ℤ)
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

set_option hygiene false in
local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "σv" => kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "Hv" => kpFinitePlaceHilbertPairing hζ v

set_option hygiene false in
local notation "jv" => kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion

/-- The radical of the local Hilbert pairing consists of the `n`-th powers. -/
theorem kpFinitePlaceHilbertPairing_radical (a : Fvˣ) :
    (∀ b, Hv a b = 1) ↔ ∃ b : Fvˣ, b ^ n = a := by
  refine Iff.trans ?_ (kpNumberFieldPlacePairing_radical_inl hζ v a)
  apply forall_congr'
  intro b
  rw [kpNumberFieldPlacePairing_finite]
  exact map_eq_one_iff _ (kpFinitePlaceCoefficientEquiv hζ v).injective

/-- The inclusion of the local cover lies over the inclusion of a diagonal matrix in the adelic
diagonal torus. -/
theorem kpNumberFieldAdelicProjection_kpFinitePlaceAdelicEmbedding (x : (σv).Extension)
    (t : Fin r → Fvˣ) (hx : x.right = diagonalUnits t) :
    kpNumberFieldAdelicProjection D₀ (jv x) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)
        (fun i => kpPlaceIdeleInclusion (.inl v) (t i)) := by
  classical
  exact kpNumberFieldAdelicProjection_localEmbedding_diagonalUnits D₀ (.inl v) _ t
    ((kpFinitePlaceCoverEquiv_right hζ v c hc ρ hJ s hs _).symm.trans
      ((congrArg NormalizedTwoCocycle.Extension.right
        ((kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).apply_symm_apply x)).trans hx))

/-- The inclusion of the local cover carries the local coefficients to the global ones. -/
theorem kpFinitePlaceAdelicEmbedding_inl (a : rootsOfUnity n Fv) :
    jv (inl σv a) = inl (D₀).cocycle ((kpFinitePlaceCoefficientEquiv hζ v).symm a) := by
  classical
  have h : (kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).symm (inl σv a) =
      inl _ ((kpFinitePlaceCoefficientEquiv hζ v).symm a) := by
    apply (kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).injective
    rw [MulEquiv.apply_symm_apply, kpFinitePlaceCoverEquiv_inl, MulEquiv.apply_symm_apply]
  change ((D₀).localEmbedding (.inl v))
    ((kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).symm (inl σv a)) = _
  rw [h, RestrictedProductCocycleData.localEmbedding_inl]

variable (hσ : ∀ t u : Fin r → Fvˣ, σv (diagonalUnits t, diagonalUnits u) = torusPairing Hv c t u)

include hσ in
/-- The inclusion of the local cover at `v` sends the center of the covered local torus into the
adelic power-center preimage. -/
theorem kpFinitePlaceAdelicEmbedding_mem_kpPowerCenterPreimage
    (x : Subgroup.center (leviPreimage (singletons r) σv)) :
    jv ((x : leviPreimage (singletons r) σv) : (σv).Extension) ∈ kpPowerCenterPreimage D₀ c := by
  obtain ⟨t, ht, hx⟩ := exists_right_eq_of_mem_center σv Hv c n hσ
    (KazhdanPatterson.kpFinitePlaceHilbertPairing_swap hζ v) (kpFinitePlace_rootsOfUnity_pow v)
    (kpFinitePlaceHilbertPairing_radical hζ v) x
  change kpNumberFieldAdelicProjection D₀ (jv _) ∈ kpPowerCenterImage K r n c
  rw [kpNumberFieldAdelicProjection_kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs _ t hx]
  exact ⟨_, map_mem_torusScalarPowerSubgroup (kpPlaceIdeleInclusion (.inl v)) c ht, rfl⟩

/-- The inclusion of the center of the covered local torus at `v` in the adelic power-center
preimage. -/
def kpFinitePlaceCenterToAdelic :
    Subgroup.center (leviPreimage (singletons r) σv) →* kpPowerCenterPreimage D₀ c :=
  ((jv).comp ((leviPreimage (singletons r) σv).subtype.comp
    (Subgroup.center (leviPreimage (singletons r) σv)).subtype)).codRestrict _
    (kpFinitePlaceAdelicEmbedding_mem_kpPowerCenterPreimage hζ v c hc ρ hJ s hs hσ)

/-- The image of `x` under `kpFinitePlaceCenterToAdelic` is `j_v x` in the adelic cover. -/
theorem kpFinitePlaceCenterToAdelic_coe (x : Subgroup.center (leviPreimage (singletons r) σv)) :
    (kpFinitePlaceCenterToAdelic hζ v c hc ρ hJ s hs hσ x : (D₀).cocycle.Extension) =
      jv ((x : leviPreimage (singletons r) σv) : (σv).Extension) := rfl

-- The identification of the completion at `v` with `placeCompletion K (.inl v)` makes the
-- elaboration of this statement slow.
set_option maxHeartbeats 1000000 in
/-- The idelic determinant of the image of a central element `z` of the covered local torus is the
idele at `v` of the local determinant of `z`. -/
theorem kpPowerCenterDeterminant_kpFinitePlaceCenterToAdelic
    (z : Subgroup.center (leviPreimage (singletons r) σv)) :
    kpPowerCenterDeterminant D₀ c (kpFinitePlaceCenterToAdelic hζ v c hc ρ hJ s hs hσ z) =
      kpPlaceIdeleInclusion (K := K) (.inl v) (kpTorusCenterDeterminant σv z) := by
  have hskew := KazhdanPatterson.kpFinitePlaceHilbertPairing_swap hζ v
  have hrad := kpFinitePlaceHilbertPairing_radical hζ v
  have hA := kpFinitePlace_rootsOfUnity_pow (n := n) v
  have key := exists_right_eq_of_mem_center σv Hv c n hσ hskew hA hrad z
  obtain ⟨t, _, ht⟩ := key
  have hp := kpNumberFieldAdelicProjection_kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs _ t ht
  rw [kpPowerCenterDeterminant_apply, kpFinitePlaceCenterToAdelic_coe, hp,
    det_diagonalMatrixUnits, kpTorusCenterDeterminant_apply, ht, det_diagonalUnits_eq_prod]
  exact (map_prod (kpPlaceIdeleInclusion (K := K) (.inl v)) t Finset.univ).symm

variable [∀ w, TopologicalSpace ((D₀).localCocycle w).Extension]
  [∀ w, IsTopologicalGroup ((D₀).localCocycle w).Extension]

/-- The inclusion of the centre of the covered local torus into the covered power center is
continuous, for a topology on the local cover that makes `kpFinitePlaceCoverEquiv` a
homeomorphism. -/
theorem continuous_kpFinitePlaceCenterToAdelic
    (hOpen : ∀ᶠ w in cofinite, IsOpen ((D₀).liftedLevel w : Set ((D₀).localCocycle w).Extension))
    (Dv : LocalSplitData (projection σv))
    (hhom : @IsHomeomorph _ _ _ Dv.topology (kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs)) :
    letI := Dv.topology
    letI := (D₀).adelicTopology
    Continuous (kpFinitePlaceCenterToAdelic hζ v c hc ρ hJ s hs hσ) := by
  classical
  let _ := Dv.topology
  let _ := (D₀).adelicTopology
  have hinv : Continuous (kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).symm :=
    (kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).toEquiv.continuous_symm_iff.2 hhom.isOpenMap
  have hj : Continuous (jv) :=
    ((D₀).continuous_localEmbedding hOpen (.inl v)).comp hinv
  exact (hj.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

end FinitePlace

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
