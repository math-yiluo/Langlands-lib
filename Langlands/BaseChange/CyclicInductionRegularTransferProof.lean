import Langlands.BaseChange.CyclicInductionRegularTransferRankZero
import Langlands.BaseChange.CyclicInductionRegularMeasures
import Langlands.BaseChange.CyclicInductionParameters
import Langlands.BaseChange.OrdinaryRegularProfileRestriction

/-! # Regular-support transfer for cyclic local automorphic induction -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Set _root_.Topology
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands Langlands.QuotientIntegration
  Langlands.TraceFormula
open Langlands.Topology (HasCompactOpenNeighborhoodBasis IsLocallyProfinite
  hasCompactOpenNeighborhoodBasis_of_mathlib)
open SigmaLiftCharacterIdentity (coefficients coefficients_conj continuous_coefficients)

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v

private theorem descend_regular_profile
    {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] [T2Space B] {p : X → B}
    (hp : IsOpenMap p) {K : Set B} (hK : IsCompact K) (hKr : K ⊆ range p)
    (a : X → ℂ) (ha : IsLocallyConstant a)
    (hconj : ∀ x y, p x = p y → a x = a y) (hs : ∀ x, p x ∉ K → a x = 0) :
    ∃ P : SchwartzBruhat B, Function.support P ⊆ range p ∧ ∀ x, P (p x) = a x := by
  classical
  let P (t : B) : ℂ := if h : t ∈ range p then a h.choose else 0
  have hP (x : X) : P (p x) = a x := by
    rw [show P (p x) = a (mem_range_self x).choose from dite_eq_left (mem_range_self x)]
    exact hconj _ _ (mem_range_self x).choose_spec
  have hPK : Function.support P ⊆ K := by
    intro t ht
    by_contra hKt
    apply ht
    by_cases h : t ∈ range p
    · obtain ⟨x, rfl⟩ := h
      rw [hP, hs x hKt]
    · exact dite_eq_right h
  have hPl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_exists_open P).mpr
    intro t
    by_cases ht : t ∈ range p
    · obtain ⟨x, rfl⟩ := ht
      obtain ⟨U, hUo, hxU, hU⟩ := ha.exists_open x
      refine ⟨p '' U, hp _ hUo, mem_image_of_mem _ hxU, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [hP, hP]
      exact hU y hy
    · refine ⟨Kᶜ, hK.isClosed.isOpen_compl, fun h => ht (hKr h), ?_⟩
      intro t' ht'
      have hz : P t' = 0 := by
        by_contra hn
        exact ht' (hPK hn)
      rw [hz, show P t = 0 from dite_eq_right ht]
  exact ⟨⟨P, hPl, HasCompactSupport.of_support_subset_isCompact hK hPK⟩, hPK.trans hKr, hP⟩

private abbrev baseRegularLocus (K : Type u) [Field K] (n : ℕ) : Set (GeneralLinear n K) :=
  {r | IsRegularSemisimple r}

private abbrev regularCoefficientWindow {K : Type u} [Field K] {n : ℕ}
    (U : Set (Fin n → K)) : Set (GeneralLinear n K) :=
  {r | IsRegularSemisimple r ∧ coefficients r ∈ U}

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
variable {E : Type v} [Field E] [Algebra F E] [FiniteDimensional F E]
  [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E]
variable {d m : ℕ} (b : Module.Basis (Fin d) F E)
local notation "G" => GeneralLinear (m * d) F
local notation "H" => GeneralLinear m E
local notation "ι" => restrictionEmbedding b m
local notation "RG" => baseRegularLocus F (m * d)
local notation "RH" => regularRestrictionLocus (m := m) b
local notation "pG" => (fun r : RG => coefficients (Subtype.val r))
local notation "pH" => (fun r : RH => coefficients (Subtype.val r))

private abbrev restrictionRegularPoint : RH → RG := fun r => ⟨ι r.val, r.property⟩
local notation "j" => restrictionRegularPoint (m := m) b

variable {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ d)
variable (κ : Fˣ →* Circle) (hκ : κ.ker = LocalClassField.normSubgroup F E)
variable (e₀ : E) (he : e₀ ≠ 0) (hfix : σ e₀ = (-1) ^ (m * (d - 1)) * e₀)
local notation "ω" => κ.comp (GeneralLinear.determinant (n := m * d))
local notation "Δ" => inductionTransferFactor b κ σ e₀

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E] in
include hκ in
private theorem determinantCharacter_restriction (x : H) : ω (ι x) = 1 := by
  change κ (GeneralLinear.determinant (ι x)) = 1
  rw [← MonoidHom.mem_ker, hκ, determinant_restrictionEmbedding]
  exact ⟨GeneralLinear.determinant x, rfl⟩

variable [T2Space F] [T2Space E]
variable [T2Space (GeneralLinear (m * d) F)] [LocallyCompactSpace (GeneralLinear (m * d) F)]
  [SecondCountableTopology (GeneralLinear (m * d) F)]
variable [T2Space (GeneralLinear m E)] [LocallyCompactSpace (GeneralLinear m E)]
  [SecondCountableTopology (GeneralLinear m E)]
variable [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
variable [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
variable {μG : Measure (GeneralLinear (m * d) F)} {μH : Measure (GeneralLinear m E)}
  [μG.IsHaarMeasure] [μH.IsHaarMeasure]
variable {MG : RegularOrbitalMeasures (MonoidHom.id (GeneralLinear (m * d) F)) μG
  {r | IsRegularSemisimple r}}
variable {MH : RegularOrbitalMeasures (MonoidHom.id (GeneralLinear m E)) μH
  (regularRestrictionLocus (m := m) b)}
local notation "WG" => normalizedWeightedIntegral MG ω

omit [CharZero F] [T2Space F] [T2Space E] [μG.IsHaarMeasure] [μH.IsHaarMeasure] in
private theorem normalizedMatching (hMG : MG.IsNormalized) (hMH : MH.IsNormalized)
    (φ : SchwartzBruhat G) (f : SchwartzBruhat H)
    (h : ∀ γ : RH, Δ γ.val * WG (φ : G → ℂ) (j γ) = orbitalIntegral γ.val (MH.quotient γ) f) :
    AreKappaMatching b κ σ e₀ μG μH φ f := by
  intro g hg
  let γ : RH := ⟨g, hg⟩
  let r : RG := j γ
  let τH : Measure (glCentralizer g) := MH.centralizer γ
  let τG : Measure (glCentralizer (ι g)) := MG.centralizer r
  let : τH.IsHaarMeasure := MH.haar γ
  let : τH.IsMulRightInvariant := MH.rightInvariant γ
  let : τG.IsHaarMeasure := MG.haar r
  let : τG.IsMulRightInvariant := MG.rightInvariant r
  obtain ⟨kH, hkH⟩ := hMH γ
  obtain ⟨kG, hkG⟩ := hMG r
  have hmap : Measure.map (fun t : glCentralizer g => ι t.val) τH =
      Measure.map (fun t : glCentralizer (ι g) => t.val) τG := by
    change Measure.map _ (MH.centralizer γ) = Measure.map _ (MG.centralizer r)
    rw [hkH, hkG]
    exact map_restrictionCentralizer_haar b g hg kH kG
  exact KappaMatchAt.of_compatible b (τH := τH) (τG := τG)
    (MH.compatible γ) (MG.compatible r) hmap (h γ)

omit [LocallyCompactSpace H] [SecondCountableTopology H] [μH.IsHaarMeasure] in
include hσ hκ he hfix in
private theorem normalizedForward (hMG : MG.IsNormalized)
    (DG : RegularOrbitalProfileData MG pG) (DH : RegularOrbitalProfileData MH pH)
    (hH : IsLocallyProfinite H)
    (hB : HasCompactOpenNeighborhoodBasis (Fin (m * d) → F))
    (φ : SchwartzBruhat G) (hφ : Function.support φ ⊆ RG) :
    ∃ f : SchwartzBruhat H, Function.support f ⊆ RH ∧
      ∀ γ : RH, Δ γ.val * WG (φ : G → ℂ) (j γ) = orbitalIntegral γ.val (MH.quotient γ) f := by
  let A (γ : RH) := Δ γ.val * WG (φ : G → ℂ) (j γ)
  have hj : Continuous j :=
    ((isClosedEmbedding_restrictionEmbedding (m := m) b).continuous.comp continuous_subtype_val).subtype_mk _
  have hω : IsLocallyConstant (fun x : G => (ω x : ℂ)) :=
    (locallyConstant_cyclicInductionCharacter κ hκ).comp_continuous
      Matrix.GeneralLinearGroup.continuous_det
  have hωj (γ : RH) : ∀ t ∈ glCentralizer (ι γ.val), ω t = 1 :=
    kappa_eq_one_on_restrictionCentralizer b hκ γ.val γ.property
  have hA : IsLocallyConstant A :=
    (locallyConstant_inductionTransferFactor hσ b κ hκ he hfix).mul
      (locallyConstant_normalizedWeightedIntegral_pullback DG hMG hB
        exists_ordinaryRegularOrbitalChart ω hω φ hφ j hj hωj)
  have hInv (γ γ' : RH) (hp : pH γ = pH γ') : A γ = A γ' := by
    obtain ⟨x, hx⟩ := exists_conj_of_regular_coefficients_eq
      (isRegularSemisimple_of_restrictionEmbedding hσ b γ.property) hp
    have hxG : (j γ').val = (ι x)⁻¹ * (j γ).val * ι x := by
      change ι γ'.val = _
      rw [← hx, map_mul, map_mul, map_inv]
    have hw := normalizedWeightedIntegral_eq_of_conj hMG ω hxG (hωj γ) (hωj γ') (φ : G → ℂ)
    have hd : Δ γ'.val = Δ γ.val := hx ▸ inductionTransferFactor_conj b κ σ e₀ γ.val x
    rw [determinantCharacter_restriction b κ hκ x, Circle.coe_one, inv_one, one_mul] at hw
    exact (congrArg₂ (· * ·) hd hw).symm
  let KG : Set (Fin (m * d) → F) := coefficients '' Function.support φ
  have hKG : IsCompact KG := (Hecke.TestFunction.isCompact_support φ).image continuous_coefficients
  let KH := restrictionCoefficients b ⁻¹' KG
  have hKH : IsCompact KH := isCompact_preimage_restrictionCoefficients b hσ hKG
  have hKrange : KH ⊆ range pH := by
    rintro a ⟨g, hg, heq⟩
    exact exists_restriction_of_regularCoefficients b (hφ hg) heq.symm
  have hSupp (γ : RH) (hγ : pH γ ∉ KH) : A γ = 0 := by
    have hγG : coefficients (ι γ.val) ∉ KG := by
      intro hg
      apply hγ
      change restrictionCoefficients b (coefficients γ.val) ∈ KG
      rwa [restrictionCoefficients_coefficients b hσ]
    have hφzero (x : G) : φ (x⁻¹ * (j γ).val * x) = 0 := by
      by_contra hn
      exact hγG ⟨_, hn, coefficients_conj x (j γ).val⟩
    have hw : WG (φ : G → ℂ) (j γ) = 0 :=
      (normalizedWeightedIntegral_congr_orbit ω (j γ) (g := 0) hφzero).trans
        (normalizedWeightedIntegral_zero ω (j γ))
    exact mul_eq_zero_of_right _ hw
  obtain ⟨P, hP, hval⟩ := descend_regular_profile DH.isOpenMap hKH hKrange A hA hInv hSupp
  obtain ⟨f, hf, heq⟩ := DH.exists_test hH continuous_id P hP
  exact ⟨f, hf, fun γ => (hval γ).symm.trans (heq γ).symm⟩

private def normalizedUpperProfile (f : SchwartzBruhat H) (γ : RH) : ℂ :=
  orbitalIntegral γ.val (MH.quotient γ) f / Δ γ.val

local notation "QH" => normalizedUpperProfile b κ e₀ (σ := σ) (MH := MH)

omit [CharZero F] [T2Space F] [T2Space E] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [μG.IsHaarMeasure] [μH.IsHaarMeasure] in
include hσ he hfix in
private theorem normalizedUpperProfile_conj (hMG : MG.IsNormalized) (hMH : MH.IsNormalized)
    (f : SchwartzBruhat H) (hc : IsKappaTransferCompatible b κ σ e₀ μH f)
    {γ γ' : RH} (x : G) (hx : ι γ'.val = x⁻¹ * ι γ.val * x) :
    QH f γ' = (ω x : ℂ)⁻¹ * QH f γ := by
  let : (MH.centralizer γ).IsHaarMeasure := MH.haar γ
  let : (MH.centralizer γ).IsMulRightInvariant := MH.rightInvariant γ
  let : (MH.centralizer γ').IsHaarMeasure := MH.haar γ'
  let : (MH.centralizer γ').IsMulRightInvariant := MH.rightInvariant γ'
  obtain ⟨k, hk⟩ := hMH γ
  obtain ⟨k', hk'⟩ := hMH γ'
  obtain ⟨l, _⟩ := hMG (j γ)
  obtain ⟨l', _⟩ := hMG (j γ')
  have hm : Measure.map (fun t : glCentralizer γ'.val => ι t.val) (MH.centralizer γ') =
      Measure.map (fun t : glCentralizer γ.val => x⁻¹ * ι t.val * x) (MH.centralizer γ) := by
    rw [hk, hk']
    exact map_restrictionCentralizer_haar_conj b γ.property γ'.property x hx k k' l l'
  have heq := hc x γ.val γ'.val γ.property hx (MH.centralizer γ) (MH.centralizer γ')
    (MH.quotient γ) (MH.quotient γ') (MH.compatible γ) (MH.compatible γ') hm
  have hn := inductionTransferFactor_ne_zero hσ b κ he hfix γ'
  unfold normalizedUpperProfile
  rw [heq]
  calc
    _ = (ω x : ℂ)⁻¹ * (orbitalIntegral γ.val (MH.quotient γ) f / Δ γ.val) *
        (Δ γ'.val * (Δ γ'.val)⁻¹) := by
      simp only [div_eq_mul_inv, MonoidHom.comp_apply]
      ring
    _ = _ := by rw [mul_inv_cancel₀ hn, mul_one]

include hσ hκ he hfix in
private theorem normalizedReverse_onPatch (hMG : MG.IsNormalized) (hMH : MH.IsNormalized)
    (DG : RegularOrbitalProfileData MG pG) (DH : RegularOrbitalProfileData MH pH)
    (hG : IsLocallyProfinite G) (f : SchwartzBruhat H) (hf : Function.support f ⊆ RH)
    (hc : IsKappaTransferCompatible b κ σ e₀ μH f) (γ₀ : RH)
    (c : RegularOrbitalChart (MonoidHom.id G) pG) (hγ₀ : pG (j γ₀) ∈ c.parameters)
    {K : Set (Fin (m * d) → F)} (hK : IsClopen K) (hKc : IsCompact K) (hKV : K ⊆ c.parameters) :
    ∃ φ : SchwartzBruhat G, Function.support φ ⊆ regularCoefficientWindow K ∧
      ∀ γ : RH, pG (j γ) ∈ K → WG (φ : G → ℂ) (j γ) = QH f γ := by
  obtain ⟨x, s, hs, hval⟩ := exists_restrictionRepresentativeOnChart b γ₀ c hγ₀
  let i : K → c.parameters := inclusion hKV
  have hω : IsLocallyConstant (fun y : G => (ω y : ℂ)) :=
    (locallyConstant_cyclicInductionCharacter κ hκ).comp_continuous
      Matrix.GeneralLinearGroup.continuous_det
  have hωj (γ : RH) : ∀ t ∈ glCentralizer (ι γ.val), ω t = 1 :=
    kappa_eq_one_on_restrictionCentralizer b hκ γ.val γ.property
  have hωc := c.weight_trivial_of_chartPoint ω (j γ₀) hγ₀ (hωj γ₀)
  have hQ : IsLocallyConstant (QH f) :=
    (DH.locallyConstant f hf).div (locallyConstant_inductionTransferFactor hσ b κ hκ he hfix)
  let P₀ : SchwartzBruhat K :=
    let : CompactSpace K := isCompact_iff_compactSpace.mp hKc
    ⟨fun z => (ω x : ℂ) * QH f (s (i z)),
      (IsLocallyConstant.const (ω x : ℂ)).mul
        (hQ.comp_continuous (hs.comp (continuous_inclusion hKV))),
      HasCompactSupport.of_compactSpace _⟩
  let P := SchwartzBruhat.extendZero hK.2 P₀
  have hPrange : Function.support P ⊆ range pG := by
    intro a ha
    have h : a ∈ K := by
      by_contra hn
      exact ha (SchwartzBruhat.extendZero_apply_of_not_mem _ _ hn)
    exact ⟨c.representative ⟨a, hKV h⟩, c.representative_parameter _⟩
  obtain ⟨ψ, hψ, hψval⟩ := DG.exists_test hG continuous_id P hPrange
  let φ := c.modifyTest ω hωc DG.isOpen DG.continuous hω hK hKV Inv.inv ψ hψ
  have hφRG := c.support_modifyTest ω hωc DG.isOpen DG.continuous hω hK hKV Inv.inv ψ hψ
  refine ⟨φ, ?_, ?_⟩
  · intro y hy
    have hyR := hφRG hy
    refine ⟨hyR, ?_⟩
    by_contra hn
    exact hy (c.modifyTest_apply_of_not_mem ω hωc DG.isOpen DG.continuous hω hK hKV
      Inv.inv ψ hψ ⟨y, hyR⟩ hn)
  · intro γ hγ
    let r := j γ
    let t : c.parameters := ⟨pG r, hKV hγ⟩
    let z := c.representative t
    obtain ⟨a, ha⟩ := c.exists_chart_mk r (hKV hγ)
    have hconj : r.val = a⁻¹ * z.val * a := by
      have hh := c.apply_mk t a
      rw [ha] at hh
      exact hh
    have hconjH : ι γ.val = (x⁻¹ * a)⁻¹ * ι (s t).val * (x⁻¹ * a) := by
      rw [hval t]
      change r.val = (x⁻¹ * a)⁻¹ * (x⁻¹ * z.val * x) * (x⁻¹ * a)
      rw [hconj]
      group
    have hsec : WG (φ : G → ℂ) z = (ω x : ℂ) * QH f (s t) := by
      have hzω := c.weight_trivial_representative ω hωc t
      change normalizedWeightedIntegral MG ω (φ : G → ℂ) (c.representative t) = _
      rw [normalizedWeightedIntegral_of_trivial (M := MG) ω (φ : G → ℂ) (c.representative t) hzω]
      change weightedOrbitalIntegral ω _ hzω (MG.quotient (c.representative t))
        (c.modifyTest ω hωc DG.isOpen DG.continuous hω hK hKV Inv.inv ψ hψ) = _
      rw [c.twistedOrbitalIntegral_representative ω hωc DG.isOpen DG.continuous hω hK hKV ψ hψ t hγ,
        hψval, c.representative_parameter, SchwartzBruhat.extendZero_apply_of_mem _ _ hγ]
    have hw := normalizedWeightedIntegral_eq_of_conj hMG ω hconj
      (c.weight_trivial_representative ω hωc t) (hωj γ) (φ : G → ℂ)
    have hcov := normalizedUpperProfile_conj b hσ κ e₀ he hfix hMG hMH f hc (x⁻¹ * a) hconjH
    have hchar : (ω (x⁻¹ * a) : ℂ)⁻¹ = (ω a : ℂ)⁻¹ * (ω x : ℂ) := by
      simp [map_mul, map_inv, mul_inv_rev]
    rw [hsec] at hw
    rw [hw, hcov, hchar, mul_assoc]

include hσ hκ he hfix in
private theorem normalizedReverse (hMG : MG.IsNormalized) (hMH : MH.IsNormalized)
    (DG : RegularOrbitalProfileData MG pG) (DH : RegularOrbitalProfileData MH pH)
    (hG : IsLocallyProfinite G) (hB : HasCompactOpenNeighborhoodBasis (Fin (m * d) → F))
    (f : SchwartzBruhat H) (hf : Function.support f ⊆ RH)
    (hc : IsKappaTransferCompatible b κ σ e₀ μH f) :
    ∃ φ : SchwartzBruhat G, Function.support φ ⊆ RG ∧
      ∀ γ : RH, Δ γ.val * WG (φ : G → ℂ) (j γ) = orbitalIntegral γ.val (MH.quotient γ) f := by
  classical
  let k (γ : RH) := pG (j γ)
  let S := k '' (Subtype.val ⁻¹' Function.support f : Set RH)
  have hj : Continuous j :=
    ((isClosedEmbedding_restrictionEmbedding (m := m) b).continuous.comp continuous_subtype_val).subtype_mk _
  have hS : IsCompact S := by
    have hK : IsCompact (Subtype.val ⁻¹' Function.support f : Set RH) :=
      (IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hf)).mpr
        (Hecke.TestFunction.isCompact_support f)
    exact hK.image (DG.continuous.comp hj)
  have hlocal (y : S) :
      ∃ U : Set (Fin (m * d) → F), y.val ∈ U ∧ IsClopen U ∧ IsCompact U ∧
        ∀ V : Set (Fin (m * d) → F), IsClopen V → IsCompact V → V ⊆ U →
        ∃ φ : SchwartzBruhat G, Function.support φ ⊆ regularCoefficientWindow V ∧
          ∀ γ : RH, k γ ∈ V → WG (φ : G → ℂ) (j γ) = QH f γ := by
    obtain ⟨γ, _, hγ⟩ := y.property
    obtain ⟨c, hc'⟩ := exists_ordinaryRegularOrbitalChart (j γ)
    obtain ⟨U, hy, hUo, hUc, hUV⟩ := hB y.val c.parameters (c.isOpen.mem_nhds (hγ ▸ hc'))
    refine ⟨U, hy, ⟨hUc.isClosed, hUo⟩, hUc, fun V hV hVc hVU => ?_⟩
    exact normalizedReverse_onPatch b hσ κ hκ e₀ he hfix hMG hMH DG DH hG f hf hc γ c hc'
      hV hVc (hVU.trans hUV)
  choose U hU hUcl hUc hUsolve using hlocal
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover U (fun y => (hUcl y).2) (by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hU ⟨y, hy⟩⟩)
  let C (s : Finset S) := ⋃ y ∈ s, U y
  have hCover (s : Finset S) :
      ∃ φ : SchwartzBruhat G, Function.support φ ⊆ regularCoefficientWindow (C s) ∧
        ∀ γ : RH, k γ ∈ C s → WG (φ : G → ℂ) (j γ) = QH f γ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, fun _ h => by simp [C] at h⟩
    | insert y s _ ih =>
      obtain ⟨φ, hφ, hφval⟩ := ih
      let V := U y \ C s
      have hCcl : IsClopen (C s) := isClopen_biUnion_finset fun a _ => hUcl a
      have hV : IsClopen V := (hUcl y).diff hCcl
      have hVc : IsCompact V := (hUc y).diff hCcl.2
      obtain ⟨ψ, hψ, hψval⟩ := hUsolve y V hV hVc sdiff_subset
      have hUnion : C (insert y s) = U y ∪ C s := Finset.set_biUnion_insert y s U
      refine ⟨φ + ψ, ?_, ?_⟩
      · intro g hg
        have hg' : φ g ≠ 0 ∨ ψ g ≠ 0 := by
          by_contra hn
          push Not at hn
          exact hg (by simp [hn.1, hn.2])
        rw [hUnion]
        exact hg'.elim (fun h => ⟨(hφ h).1, Or.inr (hφ h).2⟩)
          (fun h => ⟨(hψ h).1, Or.inl (hψ h).2.1⟩)
      · intro γ hγ
        rw [hUnion] at hγ
        by_cases h : k γ ∈ C s
        · have ha (a : G) : ψ (a⁻¹ * (j γ).val * a) = 0 := by
            by_contra hn
            exact (hψ hn).2.2 (by simpa [k, coefficients_conj] using h)
          exact (normalizedWeightedIntegral_congr_orbit ω (j γ)
            (f := (φ + ψ : SchwartzBruhat G)) (g := φ) (fun a => by simp [ha a])).trans (hφval γ h)
        · have h' : k γ ∈ V := ⟨hγ.resolve_right h, h⟩
          have ha (a : G) : φ (a⁻¹ * (j γ).val * a) = 0 := by
            by_contra hn
            exact h (by simpa [k, coefficients_conj] using (hφ hn).2)
          exact (normalizedWeightedIntegral_congr_orbit ω (j γ)
            (f := (φ + ψ : SchwartzBruhat G)) (g := ψ) (fun a => by simp [ha a])).trans (hψval γ h')
  obtain ⟨φ, hφ, hφval⟩ := hCover s
  refine ⟨φ, fun _ h => (hφ h).1, ?_⟩
  intro γ
  have hEq : WG (φ : G → ℂ) (j γ) = QH f γ := by
    by_cases h : k γ ∈ C s
    · exact hφval γ h
    · have hGzero (a : G) : φ (a⁻¹ * (j γ).val * a) = 0 := by
        by_contra hn
        exact h (by simpa [k, coefficients_conj] using (hφ hn).2)
      have hw : WG (φ : G → ℂ) (j γ) = 0 :=
        (normalizedWeightedIntegral_congr_orbit ω (j γ) (g := 0) hGzero).trans
          (normalizedWeightedIntegral_zero ω (j γ))
      have hHorb : twistedOrbitFunction (MonoidHom.id H) γ.val (f : H → ℂ) = 0 := by
        funext q
        induction q using Quotient.inductionOn with
        | h a =>
          change f (a⁻¹ * γ.val * a) = 0
          by_contra hn
          have hmem : a⁻¹ * γ.val * a ∈ RH := hf hn
          have heq : k ⟨a⁻¹ * γ.val * a, hmem⟩ = k γ := by
            change coefficients (ι (a⁻¹ * γ.val * a)) = coefficients (ι γ.val)
            rw [map_mul, map_mul, map_inv, coefficients_conj]
          exact h (hs ⟨_, hn, heq⟩)
      rw [hw, normalizedUpperProfile, orbitalIntegral, twistedOrbitalIntegral, hHorb]
      simp only [Pi.zero_apply, integral_zero, zero_div]
  have hn := inductionTransferFactor_ne_zero hσ b κ he hfix γ
  rw [hEq, normalizedUpperProfile, mul_comm (Δ γ.val)]
  exact div_mul_cancel₀ _ hn

/-- Regular-support transfer with the determinant weight, in the two independent
universes of the cyclic extension. -/
theorem cyclicInductionRegularTransfer : CyclicInductionRegularTransferStatement.{u, v} := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ σ d m hσ κ hκ b e₀ he hfix _ _ _ _ μG _ μH _
  cases m with
  | zero =>
    exact cyclicInductionRegularTransferRankZero b κ σ e₀ hσ he (by simpa using hfix) μG μH
  | succ m =>
    let : T2Space F := LocalFieldTopology.t2Space F
    let : TotallyDisconnectedSpace F := LocalFieldTopology.totallyDisconnectedSpace F
    let : T2Space E := (finiteAlgebraTopology F E).1
    let : ValuativeRel E := LocalField.FiniteExtension.valuativeRel F E
    let : IsNonarchimedeanLocalField E := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
    let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
    let : T2Space (GeneralLinear ((m + 1) * d) F) :=
      LocalFieldTopology.generalLinear_t2Space F _
    let : LocallyCompactSpace (GeneralLinear ((m + 1) * d) F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F _
    let : SecondCountableTopology (GeneralLinear ((m + 1) * d) F) :=
      LocalFieldTopology.generalLinear_secondCountableTopology F _
    let : T2Space (GeneralLinear (m + 1) E) := LocalFieldTopology.generalLinear_t2Space E _
    let : LocallyCompactSpace (GeneralLinear (m + 1) E) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace E _
    let : SecondCountableTopology (GeneralLinear (m + 1) E) :=
      LocalFieldTopology.generalLinear_secondCountableTopology E _
    let : TotallyDisconnectedSpace (GeneralLinear ((m + 1) * d) F) :=
      LocalFieldTopology.generalLinear_totallyDisconnectedSpace F _
    let : TotallyDisconnectedSpace (GeneralLinear (m + 1) E) :=
      LocalFieldTopology.generalLinear_totallyDisconnectedSpace E _
    have hG : IsLocallyProfinite (GeneralLinear ((m + 1) * d) F) :=
      Langlands.Topology.isLocallyProfinite_of_mathlib
    have hH : IsLocallyProfinite (GeneralLinear (m + 1) E) :=
      Langlands.Topology.isLocallyProfinite_of_mathlib
    have hB : HasCompactOpenNeighborhoodBasis (Fin ((m + 1) * d) → F) :=
      hasCompactOpenNeighborhoodBasis_of_mathlib
    obtain ⟨MG, hMG, DG⟩ := exists_normalizedOrdinaryProfiles F ((m + 1) * d) μG
    obtain ⟨N, hN, DN⟩ := exists_normalizedOrdinaryProfiles E (m + 1) μH
    let S := regularRestrictionLocus (m := m + 1) b
    let R : Set (GeneralLinear (m + 1) E) := {r | IsRegularSemisimple r}
    have hSR : S ⊆ R := fun _ h => isRegularSemisimple_of_restrictionEmbedding hσ b h
    have hSo : IsOpen S := (isOpen_regularSemisimple ((m + 1) * d)).preimage
      (isClosedEmbedding_restrictionEmbedding b).continuous
    have hSat (r r' : R) (hc : coefficients r.val = coefficients r'.val) (hr : r.val ∈ S) :
        r'.val ∈ S := by
      have h : coefficients (restrictionEmbedding b (m + 1) r.val) =
          coefficients (restrictionEmbedding b (m + 1) r'.val) := by
        rw [← restrictionCoefficients_coefficients b hσ, ← restrictionCoefficients_coefficients b hσ, hc]
      change IsRegularSemisimple (restrictionEmbedding b (m + 1) r'.val)
      rw [isRegularSemisimple_iff_separable_coefficients, ← h]
      exact (isRegularSemisimple_iff_separable_coefficients _).mp hr
    let MH := N.restrict hSR
    have hMH : MH.IsNormalized := hN.restrict hSR
    have DH : RegularOrbitalProfileData MH (fun r => coefficients r.val) :=
      DN.restrict hSR hSo hSat
    constructor
    · intro φ hφ
      obtain ⟨f, hf, h⟩ := normalizedForward b hσ κ hκ e₀ he hfix hMG DG DH hH hB φ hφ
      exact ⟨f, hf, normalizedMatching b κ e₀ hMG hMH φ f h⟩
    · intro f hf hc
      obtain ⟨φ, hφ, h⟩ := normalizedReverse b hσ κ hκ e₀ he hfix hMG hMH DG DH hG hB f hf hc
      exact ⟨φ, hφ, normalizedMatching b κ e₀ hMG hMH φ f h⟩

end Langlands.BaseChange
