import Langlands.Covering.KazhdanPatterson.KPAdelicLocalPower
import Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningProof
import Langlands.Covering.KazhdanPatterson.TorusRestriction

/-! # Local torus centers and adelic power-coroot characters -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField IsDedekindDomain Langlands.Global KTheory
open GlobalClassFieldTheory.Reciprocity
open GeneralLinear.BlockShape (singletons singletonLevi singletonLeviUnits)
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

local notation "V" => NumberFieldPlace K
local notation "F" => placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

private theorem kpNumberFieldAdelicProjection_localEmbedding_diagonal
    {A : Type u} [CommGroup A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) r) A)
    (v : V) (x : (D.localCocycle v).Extension) (t : Fin r → (F v)ˣ)
    (hx : x.right = diagonalUnits t) :
    kpNumberFieldAdelicProjection D (D.localEmbedding v x) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)
        (fun i => kpPlaceIdeleInclusion v (t i)) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change kpNumberFieldAdelicProjection D (D.localEmbedding v x) i j =
    Matrix.diagonal (fun k => (kpPlaceIdeleInclusion v (t k) : Adeles K)) i j
  rw [kpNumberFieldAdelicProjection_apply, D.localEmbedding_right, kpNumberFieldAdelicLinearHomeomorph_apply]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    change kpNumberFieldAdeleEquiv _ =
      kpNumberFieldAdeleEquiv (RestrictedProduct.mulSingle (fun q : V => (O q).toSubmonoid) v (t i).val)
    apply (kpNumberFieldAdeleEquiv (K := K)).injective.eq_iff.mpr
    apply RestrictedProduct.ext
    intro w
    rw [adelicLinearOfRestricted_apply]
    by_cases hw : w = v
    · subst w
      rw [RestrictedProduct.mulSingle_eq_same, RestrictedProduct.mulSingle_eq_same, hx,
        diagonalUnits_val, Matrix.diagonal_apply_eq]
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw, RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
      simp
  · rw [Matrix.diagonal_apply_ne _ hij, ← map_zero (kpNumberFieldAdeleEquiv (K := K))]
    apply (kpNumberFieldAdeleEquiv (K := K)).injective.eq_iff.mpr
    apply RestrictedProduct.ext
    intro w
    rw [adelicLinearOfRestricted_apply]
    change (RestrictedProduct.mulSingle
      (adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) r) v x.right w) i j = 0
    by_cases hw : w = v
    · subst w
      rw [RestrictedProduct.mulSingle_eq_same, hx, diagonalUnits_val, Matrix.diagonal_apply_ne _ hij]
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
      simp [hij]

omit [NeZero n] in
private theorem map_mem_torusScalarPowerSubgroup {U W : Type*} [CommGroup U] [CommGroup W]
    (f : U →* W) (c : ℤ) {t : Fin r → U} (ht : t ∈ torusScalarPowerSubgroup c n r) :
    (fun i => f (t i)) ∈ torusScalarPowerSubgroup c n r := by
  obtain ⟨δ, ⟨b, hb⟩, h⟩ := ht
  refine ⟨f δ, ⟨f b, ?_⟩, fun i => ?_⟩
  · change b ^ n = δ ^ ((r : ℤ) - 1 + 2 * r * c) at hb
    change (f b) ^ n = (f δ) ^ ((r : ℤ) - 1 + 2 * r * c)
    rw [← map_pow, hb, map_zpow]
  · obtain ⟨a, ha⟩ := h i
    change a ^ n = t i / δ at ha
    refine ⟨f a, ?_⟩
    change (f a) ^ n = f (t i) / f δ
    rw [← map_pow, ha, map_div]

private theorem singletonLeviPreimage_eq_diagonalPreimage {L A : Type*} [Field L] [CommGroup A]
    (σ : CentralTwoCocycle (GeneralLinear r L) A) :
    leviPreimage (singletons r) σ = diagonalPreimage σ := by
  ext x
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨singletonLeviUnits L m, ?_⟩
    rw [← leviEmbedding_singletonLevi_eq_diagonalUnits,
      GeneralLinear.BlockShape.singletonLevi_singletonLeviUnits]
    exact hm
  · rintro ⟨t, ht⟩
    exact ⟨singletonLevi L t, (leviEmbedding_singletonLevi_eq_diagonalUnits t).trans ht⟩

namespace WeilHilbertSymbol

variable (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "Q" => kpNumberFieldLocalBruhatCocycle hζ c hc ρ
local notation "η" => kpNumberFieldPlacePairing hζ
local notation "e" => kpNumberFieldLocalBruhatEquiv hζ c hc ρ hJ s hs
local notation "hdiag" => kpNumberFieldLocalBruhatCocycle_diagonal hζ c hc ρ hcoeff

omit [NumberField K] [NeZero n] in
private theorem coefficient_pow (a : rootsOfUnity n K) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)

private theorem pairing_skew (v : V) (a b : (F v)ˣ) : η v b a = (η v a b)⁻¹ := by
  rw [kpNumberFieldPlacePairing_apply hζ v b a, kpNumberFieldPlacePairing_apply hζ v a b,
    SteinbergSymbol.swap (placeSteinbergSymbol hζ v) b a]

private theorem finitePlaceSteinbergSymbol_eq_one_iff (v : Langlands.Global.FinitePlace K)
    (a b : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
    finitePlaceSteinbergSymbol v hζ a b = 1 ↔
      hilbertNormResiduePairing (primitiveRoots_finitePlaceCompletion_nonempty hζ v) a b = 1 := by
  let eζ := rootsOfUnityEquivOfRingHom
    (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion) hζ
  have h : finitePlaceSteinbergSymbol v hζ a b =
      eζ.symm (hilbertNormResidue (primitiveRoots_finitePlaceCompletion_nonempty hζ v) a b) := rfl
  rw [h, hilbertNormResiduePairing_apply, map_eq_one_iff eζ.symm eζ.symm.injective]

private theorem finitePlaceSteinbergSymbol_radical (v : Langlands.Global.FinitePlace K)
    (a : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
    (∀ b, finitePlaceSteinbergSymbol v hζ a b = 1) ↔
      ∃ b : (HeightOneSpectrum.adicAbv K v).Completionˣ, b ^ n = a := by
  let ζv := primitiveRoots_finitePlaceCompletion_nonempty hζ v
  exact (forall_congr' (finitePlaceSteinbergSymbol_eq_one_iff hζ v a)).trans
    (hilbertNormResiduePairing_radical ζv (H := hilbertNormResiduePairing ζv) (Or.inl rfl) a)

/-- The left radical of the number-field KP pairing at a finite place is the group of
`n`-th powers in the multiplicative group of the completion. -/
theorem kpNumberFieldPlacePairing_radical_inl (v : Langlands.Global.FinitePlace K) (a : (F (.inl v))ˣ) :
    (∀ b, η (.inl v) a b = 1) ↔ ∃ b : (F (.inl v))ˣ, b ^ n = a := by
  refine Iff.trans ?_ (finitePlaceSteinbergSymbol_radical hζ v a)
  apply forall_congr'
  intro b
  rw [kpNumberFieldPlacePairing_apply, SteinbergSymbol.swap (placeSteinbergSymbol hζ (.inl v)) a b,
    inv_eq_one]
  rfl

include hcoeff in
/-- Transport a central element of the local covered torus through Bruhat coordinates
and insert it at its place in the adelic power-center preimage. -/
def kpNumberFieldLocalCenterToAdelic (v : V)
    (hrad : ∀ a : (F v)ˣ, (∀ b, η v a b = 1) ↔ ∃ b : (F v)ˣ, b ^ n = a) :
    Subgroup.center (leviPreimage (singletons r) (Q v)) →* kpPowerCenterPreimage D₀ c := by
  let T := leviPreimage (singletons r) (Q v)
  let j := ((D₀).localEmbedding v).comp ((e v).symm.toMonoidHom.comp
    (T.subtype.comp (Subgroup.center T).subtype))
  refine j.codRestrict _ fun x => ?_
  let hσ := hdiag v
  let hT := (singletonLeviPreimage_eq_diagonalPreimage (Q v)).symm
  let eT : TorusCover (r := r) (η v) c ≃* T :=
    (torusCoverEquiv (Q v) (η v) c hσ).trans (MulEquiv.subgroupCongr hT)
  let y := eT.symm x.val
  have hy : y ∈ Subgroup.center (TorusCover (r := r) (η v) c) := by
    rw [← Subgroup.map_center_eq eT.symm]
    exact ⟨x.val, x.property, rfl⟩
  rw [torusCover_center_eq, torusRadical_eq_scalarPowerSubgroup (η v) c n
    (pairing_skew hζ v) coefficient_pow hrad] at hy
  let t := y.right
  have ht : t ∈ torusScalarPowerSubgroup c n r := hy
  have hp : diagonalUnits t = x.val.val.right := by
    rw [← eT.apply_symm_apply x.val]
    change diagonalUnits t =
      (↑(MulEquiv.subgroupCongr hT (torusCoverEquiv (Q v) (η v) c hσ y)) : (Q v).Extension).right
    rw [MulEquiv.subgroupCongr_apply, torusCoverEquiv_right]
  have hright : ((e v).symm x.val.val).right = diagonalUnits t := by
    have hn : (n : F v) ≠ 0 := by
      intro hz
      apply (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : K) ≠ 0)
      apply (algebraMap K (F v)).injective
      rw [map_natCast, map_zero, hz]
    have h := kpLevelNormalizedBruhatEquiv_right (hc v) (ρ v) (s v) hn
      coefficient_pow (η v) c ((e v).symm x.val.val)
    change (e v ((e v).symm x.val.val)).right = _ at h
    rw [MulEquiv.apply_symm_apply] at h
    exact h.symm.trans hp.symm
  change kpNumberFieldAdelicProjection D₀ ((D₀).localEmbedding v ((e v).symm x.val.val)) ∈
    kpPowerCenterImage K r n c
  rw [kpNumberFieldAdelicProjection_localEmbedding_diagonal D₀ v _ t hright]
  exact ⟨_, map_mem_torusScalarPowerSubgroup (kpPlaceIdeleInclusion v) c ht, rfl⟩

include hcoeff in
/-- The restriction of an adelic inducing character to the covered torus center at
a finite place, in local Bruhat coordinates. -/
def kpNumberFieldFiniteCenterCharacter
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (v : Langlands.Global.FinitePlace K) :
    Subgroup.center (leviPreimage (singletons r) (Q (.inl v))) →* ℂˣ :=
  ω.comp (kpNumberFieldLocalCenterToAdelic hζ c hc ρ hJ s hs hcoeff (.inl v)
    (kpNumberFieldPlacePairing_radical_inl hζ v))

section HeckeComponents

variable [∀ v, TopologicalSpace
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
    Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))
  (σ : RationalGL K r →* (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
    (σ γ) = AdelicGL.rational K r γ)
  (ε : rootsOfUnity n K →* ℂˣ)
  (ω : kpPowerCenterPreimage (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c →* ℂˣ)
  (hω : IsKPEisensteinCharacter (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c σ ε ω)

include hω in
/-- The root-power character of the restricted inducing character is the finite Hecke
component transported to the completion used in the covered torus. -/
theorem kpNumberFieldFiniteCenterCharacter_rootPower {i j : Fin r} (hij : i ≠ j)
    (v : Langlands.Global.FinitePlace K) :
    kpRootPowerCharacter (Q (.inl v)) (η (.inl v)) c n coefficient_pow (hdiag (.inl v))
      (kpNumberFieldFiniteCenterCharacter hζ c hc ρ hJ s hs hcoeff ω v) i j =
    ((kpAdelicPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε ω hω hij).finiteComponent
      v).toMonoidHom.comp (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom) := by
  apply MonoidHom.ext
  intro a
  change ω (kpNumberFieldLocalPowerCoroot hζ c hc ρ hJ s hs hcoeff (.inl v) hij a) = _
  exact (kpAdelicPowerHeckeCharacter_finiteComponent hζ c hc ρ hJ s hs hcoeff hOpen hπ
    σ hσ ε ω hω hij v a).symm

end HeckeComponents

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
