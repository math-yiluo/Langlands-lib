import Langlands.Covering.KazhdanPatterson.KPRankTwoCentralCharacterAgreementStatement
import Langlands.Covering.KazhdanPatterson.KPDiscreteCentralCharacter
import Langlands.Covering.KazhdanPatterson.KPTraceAdelicScalarPower
import Langlands.KTheory.NumberFieldIdelicHilbertOrthogonality
import Langlands.Automorphic.Unramified.HeckeLocalComponentRigidityProof

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open WeilHilbertSymbol Unramified.HeckeRigidity

section Comparison

variable {K : Type} [Field K] [NumberField K]

private theorem equal_on_ideles (χ η : Ideles K →ₜ* ℂˣ)
    (hχ : ∀ a : Kˣ, χ (Global.diagonalUnits K a) = 1)
    (hη : ∀ a : Kˣ, η (Global.diagonalUnits K a) = 1)
    (hloc : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∀ a : (placeCompletion K (.inl v))ˣ,
        χ (kpPlaceIdeleInclusion (.inl v) a) = η (kpPlaceIdeleInclusion (.inl v) a)) :
    ∀ x, χ x = η x := by
  classical
  let X := HeckeCharacter.ofIdeleCharacter χ hχ
  let Y := HeckeCharacter.ofIdeleCharacter η hη
  let S := (eventually_cofinite.mp hloc).toFinset
  have hS : ∀ v ∉ S, X.finiteComponent v = Y.finiteComponent v := by
    intro v hv
    have hv' : ∀ a : (placeCompletion K (.inl v))ˣ,
        χ (kpPlaceIdeleInclusion (.inl v) a) = η (kpPlaceIdeleInclusion (.inl v) a) := by
      by_contra hn
      exact hv (Set.Finite.mem_toFinset _ |>.mpr hn)
    ext1 u
    obtain ⟨a, rfl⟩ := (finitePlaceCompletionUnitsContinuousMulEquiv v).surjective u
    exact (heckeCharacter_onIdeles_kpPlaceIdeleInclusion_inl X v a).symm.trans
      ((hv' a).trans (heckeCharacter_onIdeles_kpPlaceIdeleInclusion_inl Y v a))
  have hloc' : localRatio X Y S = fun _ => 1 :=
    (denseRange_localDiagonal (K := K) S).equalizer (continuous_localRatio X Y S)
      continuous_const (funext (localRatio_localDiagonal X Y S hS))
  have he : X = Y := eq_of_ratio_eq_one X Y fun x => by
    rw [ratio_eq_localRatio X Y S hS x, hloc']
  exact fun x => congrArg (fun Z : HeckeCharacter K => Z (ideleClassMap K x)) he

variable {n : ℕ} [NeZero n]
local notation "eI" => _root_.IdeleGroup.equivAdeleRingUnits (K := K)

private theorem scalar_decomposition (hζ : (primitiveRoots n K).Nonempty) (x : Ideles K)
    (h : ∀ t : Fin 2 → IdeleGroup K, torusCommutatorPairing (ideleHilbertPairing hζ)⁻¹ 0
      (fun _ : Fin 2 => (eI).symm x) t = 1) :
    ∃ (a : Kˣ) (b : Ideles K), x = Global.diagonalUnits K a * b ^ n := by
  have hskew (a b) : (ideleHilbertPairing hζ)⁻¹ b a = ((ideleHilbertPairing hζ)⁻¹ a b)⁻¹ :=
    congrArg Inv.inv (ideleHilbertPairing_swap hζ a b)
  have he (y : Kˣ) : ideleHilbertPairing hζ ((eI).symm x) (IdeleGroup.principalIdele K y) = 1 := by
    have hp := h (Pi.mulSingle 0 (IdeleGroup.principalIdele K y))
    rw [torusCommutatorPairing_mulSingle _ hskew, diagonalDeterminant_apply,
      Fin.prod_univ_two, mul_zero, zero_add, zpow_one, mul_div_cancel_right] at hp
    exact inv_eq_one.mp hp
  have hm := (forall_ideleHilbertPairing_principalIdele_eq_one_iff hζ _).mp he
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hb⟩ := Subgroup.mem_sup.mp hm
  refine ⟨a, (eI) b, ?_⟩
  change IdeleGroup.principalIdele K a * b ^ n = (eI).symm x at hb
  have heq := congrArg (eI) hb
  rw [map_mul, map_pow, MulEquiv.apply_symm_apply] at heq
  exact heq.symm

variable (hζ : (primitiveRoots n K).Nonempty)
  (hc : ∀ v : KTheory.NumberFieldPlace K, (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K, (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot 3) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
local notation "P" => kpNumberFieldAdelicProjection D₀
local notation "E" => NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.cocycle D₀)
local notation "L" => adelicScalarPowerHom hζ 0 hc ρ hJ s hs hcoeff

include hcoeff in
private theorem central_projection (z : Subgroup.center E) :
    ∃ (γ : RationalGL K 2) (b : Ideles K), P z.val = AdelicGL.rational K 2 γ * P (L b).val := by
  have hz : P z.val ∈ Subgroup.center (AdelicGL K 2) := by
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    obtain ⟨y, rfl⟩ := kpNumberFieldAdelicProjection_surjective D₀ g
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.property y]
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨x, hx⟩ := hz
  have hx' : P z.val = scalar x := hx.symm
  have hx'' : P z.val = kpIdelicDiagonal K 2 (fun _ => (eI).symm x) := by
    rw [hx']
    apply Units.ext
    change Matrix.scalar (Fin 2) x.val = Matrix.diagonal (fun _ => (eI ((eI).symm x)).val)
    rw [MulEquiv.apply_symm_apply]
    rfl
  obtain ⟨a, b, hab⟩ := scalar_decomposition hζ x fun t => by
    obtain ⟨y, hy⟩ := kpNumberFieldAdelicProjection_surjective D₀ (kpIdelicDiagonal K 2 t)
    exact (kpIdelicDiagonal_commute_iff hζ 0 D₀ hc ρ s
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ) (ideleHilbertPairing hζ)⁻¹
      (Or.inr ⟨rfl, rfl⟩) (fun _ => rfl) hcoeff hx'' hy).mp
      (Subgroup.mem_center_iff.mp z.property y).symm
  refine ⟨scalar a, b, ?_⟩
  rw [hx', hab, map_mul]
  congr 1
  · change _ = AdelicGL.rational K 2 (GroupScheme.GeneralLinear.diagonalMatrixUnits K (fun _ => a))
    rw [rational_diagonalMatrixUnits]
    rfl
  · exact (projection_adelicScalarPower hζ 0 hc ρ hJ s hs b).symm

section Rational

variable {r : ℕ} {A : Type*} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)
  {ε : A →* ℂˣ} {V V' : Submodule ℂ (Lp ℂ 2 ν)}

private theorem value_on_kernel (χ : KPDiscreteCentralCharacter hν V)
    (hV : IsKPDiscreteAutomorphicRepresentation ν hν ε V)
    (z : Subgroup.center D.cocycle.Extension) (hz : kpNumberFieldAdelicProjection D z.val = 1) :
    χ.character z = ε z.val.left := by
  obtain ⟨w, hw, hn⟩ := (Submodule.ne_bot_iff V).mp hV.2.2.1
  apply Units.ext
  apply smul_left_injective ℂ hn
  refine (χ.acts z w hw).symm.trans (Eq.trans ?_ (hV.1 hw z.val.left))
  exact congrArg (fun g => kpL2RightAction ν hν g w)
    ((kpNumberFieldAdelicProjection_eq_one_iff D z.val).mp hz)

private theorem equal_above_rational (χ : KPDiscreteCentralCharacter hν V)
    (η : KPDiscreteCentralCharacter hν V')
    (hV : IsKPDiscreteAutomorphicRepresentation ν hν ε V)
    (hV' : IsKPDiscreteAutomorphicRepresentation ν hν ε V')
    (z : Subgroup.center D.cocycle.Extension) (γ : RationalGL K r)
    (hz : kpNumberFieldAdelicProjection D z.val = kpNumberFieldAdelicProjection D (σ γ)) :
    χ.character z = η.character z := by
  have hk : kpNumberFieldAdelicProjection D (z.val * (σ γ)⁻¹) = 1 := by
    rw [map_mul, map_inv, hz, mul_inv_cancel]
  let q : Subgroup.center D.cocycle.Extension :=
    ⟨_, kpNumberFieldAdelicProjection_ker_le_center D (MonoidHom.mem_ker.mpr hk)⟩
  have he : χ.character q = η.character q :=
    (value_on_kernel hν χ hV q hk).trans (value_on_kernel hν η hV' q hk).symm
  have ht : (q⁻¹ * z).val ∈ kpAutomorphicSubgroup D σ := by
    refine Subgroup.mem_sup_right (show (q⁻¹ * z).val ∈ σ.range from ⟨γ, ?_⟩)
    change σ γ = (z.val * (σ γ)⁻¹)⁻¹ * z.val
    group
  have ht₁ := χ.trivial _ ht
  have ht₂ := η.trivial _ ht
  rw [map_mul, map_inv, he] at ht₁
  rw [map_mul, map_inv] at ht₂
  exact mul_left_cancel (ht₁.trans ht₂.symm)

end Rational

end Comparison

set_option maxHeartbeats 1800000 in
/-- Common isotypicity at almost every finite place determines the full central character. -/
theorem kpRankTwoCentralCharacterAgreement : KPRankTwoCentralCharacterAgreementStatement := by
  intro K _ _ _ n _ hζ hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε _ ν hν _ hfin V V' hV hV' hloc
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor
  let := D.adelicTopology
  have hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K 2 γ :=
    WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 hc ρ hJ s hs hcoeff hTor
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := fun a => Subtype.ext a.property
  obtain ⟨χ⟩ := nonempty_kpDiscreteCentralCharacter hν hσ hOpen hπ (by decide : 2 ≠ 0) hA hV
  obtain ⟨η⟩ := nonempty_kpDiscreteCentralCharacter hν hσ hOpen hπ (by decide : 2 ≠ 0) hA hV'
  let L := adelicScalarPowerHom hζ 0 hc ρ hJ s hs hcoeff
  have hL : Continuous L := continuous_adelicScalarPowerHom hζ 0 hc ρ hJ s hs hcoeff hOpen hπ
  have hdiag (a : Kˣ) : (L (Global.diagonalUnits K a)).val ∈ kpAutomorphicSubgroup D σ := by
    apply Subgroup.mem_sup_right
    exact ⟨scalar (a ^ n), (adelicScalarPower_principal hζ 0 hc ρ hJ s hs σ hσ a).symm⟩
  have he : ∀ b, χ.character (L b) = η.character (L b) := by
    refine equal_on_ideles ⟨χ.character.comp L, χ.continuous.comp hL⟩
      ⟨η.character.comp L, η.continuous.comp hL⟩
      (fun a => χ.trivial _ (hdiag a)) (fun a => η.trivial _ (hdiag a)) ?_
    filter_upwards [hloc] with v hv
    obtain ⟨W, _, _, τ, Dv, _, hirr, _, h, h'⟩ := hv
    intro a
    let z := L (kpPlaceIdeleInclusion (.inl v) a)
    let g := scalarPowerLift (kpFinitePlaceTwistedCocycle hζ v 0 hc ρ) n a
    have hz : z.val = kpFinitePlaceTwistedAdelicEmbedding hζ v 0 hc ρ hJ s hs g :=
      adelicScalarPower_twisted hζ v 0 hc ρ hJ s hs hcoeff a
    change χ.character z = η.character z
    apply Units.ext
    exact kpL2RightAction_scalar_eq_of_isotypic hν h h' g
      (by rw [← hz]; exact χ.acts z) (by rw [← hz]; exact η.acts z)
  refine ⟨χ.character, χ.continuous, χ.trivial, χ.acts, ?_⟩
  intro z w hw
  obtain ⟨γ, b, hz⟩ := central_projection hζ hc ρ hJ s hs hcoeff z
  have hp : kpNumberFieldAdelicProjection D (z * (L b)⁻¹).val =
      kpNumberFieldAdelicProjection D (σ γ) := by
    change kpNumberFieldAdelicProjection D (z.val * (L b).val⁻¹) = _
    rw [map_mul, map_inv, hz, mul_inv_cancel_right, hσ]
  have hq := equal_above_rational hν χ η hV hV' (z * (L b)⁻¹) γ hp
  rw [map_mul, map_mul, map_inv, map_inv, he] at hq
  rw [mul_right_cancel hq]
  exact η.acts z w hw

end Langlands.KazhdanPatterson
