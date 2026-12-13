import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLocalFactorizationProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteEquivariance

/-! # Finite-place expansions preserving archimedean compact finiteness -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear (BlockShape permutation)
open GeneralLinear.BlockShape (singletons singletonLevi singletonLeviUnits)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Manifold NNReal commutatorElement

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

open _root_.Topology
open scoped Classical

section Transport

variable {X : Type*} [Group X] (C : Subgroup X) {W₀ W : Submodule ℂ (X → ℂ)}

local notation "R" => Whittaker.rightTranslation ℂ X
set_option hygiene false in
local notation "V" => (FiniteVectors.subrepresentation ((R).comp C.subtype)).toSubmodule

private theorem finite_image_of_translate (e : W₀ ≃ₗ[ℂ] W)
    (hW₀ : ∀ F ∈ W₀, ∀ g, R g F ∈ W₀)
    (he : ∀ (F : W₀) (g : X) (hF : R g F ∈ W₀), (e ⟨_, hF⟩ : X → ℂ) = R g (e F))
    (f : W₀) (hf : (f : X → ℂ) ∈ V) : (e f : X → ℂ) ∈ V := by
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (W.subtype ∘ₗ e.toLinearMap)
  let ρ := (R).comp C.subtype
  have : Module.Finite ℂ (FiniteVectors.orbitSpan ρ f.val) := hf
  change Module.Finite ℂ (FiniteVectors.orbitSpan ρ (e f).val)
  refine Submodule.finiteDimensional_of_le (S₂ := (FiniteVectors.orbitSpan ρ f.val).map L) ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  refine ⟨_, FiniteVectors.action_mem_orbitSpan ρ k f.val, ?_⟩
  exact (LinearMap.congr_fun hL ⟨_, hW₀ _ f.2 k.val⟩).trans (he f k.val _)

/-- An equivalence commuting with right translation on a stable source restricts to the
vectors finite under a subgroup. -/
theorem exists_restrict_finite_rightTranslation (e : W₀ ≃ₗ[ℂ] W)
    (hW₀ : ∀ F ∈ W₀, ∀ g, R g F ∈ W₀)
    (he : ∀ (F : W₀) (g : X) (hF : R g F ∈ W₀), (e ⟨_, hF⟩ : X → ℂ) = R g (e F)) :
    ∃ e' : (W₀ ⊓ V : Submodule ℂ (X → ℂ)) ≃ₗ[ℂ] (W ⊓ V : Submodule ℂ (X → ℂ)),
      ∀ (F : ↥(W₀ ⊓ V : Submodule ℂ (X → ℂ))) (g : X) (hF : R g F ∈ (W₀ ⊓ V : Submodule ℂ (X → ℂ))),
        (e' ⟨_, hF⟩ : X → ℂ) = R g (e' F) := by
  have hW : ∀ F ∈ W, ∀ g, R g F ∈ W := by
    intro F hF g
    have h := he (e.symm ⟨F, hF⟩) g (hW₀ _ (e.symm _).2 g)
    rw [LinearEquiv.apply_symm_apply] at h
    rw [← h]
    exact (e _).2
  have hs : ∀ (F : W) (g : X) (hF : R g F ∈ W), (e.symm ⟨_, hF⟩ : X → ℂ) = R g (e.symm F) := by
    intro F g hF
    have hmem := hW₀ _ (e.symm F).2 g
    have h := he (e.symm F) g hmem
    rw [LinearEquiv.apply_symm_apply] at h
    have h' : e ⟨_, hmem⟩ = ⟨_, hF⟩ := Subtype.ext h
    rw [← h', LinearEquiv.symm_apply_apply]
  refine ⟨{ toFun := fun f => ⟨_, (e ⟨f.val, f.2.1⟩).2, finite_image_of_translate C e hW₀ he _ f.2.2⟩
            invFun := fun f => ⟨_, (e.symm ⟨f.val, f.2.1⟩).2,
              finite_image_of_translate C e.symm hW hs _ f.2.2⟩
            left_inv := fun f => Subtype.ext (congrArg (fun x : W₀ => x.val) (e.symm_apply_apply ⟨f.val, f.2.1⟩))
            right_inv := fun f => Subtype.ext (congrArg (fun x : W => x.val) (e.apply_symm_apply ⟨f.val, f.2.1⟩))
            map_add' := fun f g => Subtype.ext (congrArg (fun x : W => x.val)
              (map_add e ⟨f.val, f.2.1⟩ ⟨g.val, g.2.1⟩))
            map_smul' := fun a f => Subtype.ext (congrArg (fun x : W => x.val)
              (map_smul e a ⟨f.val, f.2.1⟩)) }, fun F g hF => he ⟨_, F.2.1⟩ g hF.1⟩

end Transport

section Membership

open Langlands.Global Langlands.Covering.GenuineAutomorphic NumberField IsDedekindDomain
open scoped Classical

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {Dσ : LocalSplitData (projection σ)} {εσ : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) (P : KPPrincipalSeriesCharacter σ Dσ εσ)
  {K : Type*} [Field K] [NumberField K] {A : Type*} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hA : ∀ a : A, a ^ n = 1)
  {v : HeightOneSpectrum (𝓞 K)} {Φ : (D.localCocycle (.inl v)).Extension ≃* σ.Extension}

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

variable {s : RationalGL K r →* D.cocycle.Extension}
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) s)
  {H : ∀ w, Subgroup (D.localCocycle w).Extension}
  (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
  (ω' : kpAdelicLocalProduct D H →* ℂˣ)

namespace RestrictedProductCocycleData

local notation "E" => D.cocycle.Extension
local notation "C" => infiniteCompactPreimage (kpNumberFieldAdelicProjection D)
set_option hygiene false in
local notation "τ" => (Whittaker.rightTranslation ℂ E).comp (C).subtype
set_option hygiene false in
local notation "V" => (FiniteVectors.subrepresentation τ).toSubmodule

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
/-- Replacing the local factor preserves compact finiteness of the original section. -/
theorem placeSection_mem_infiniteCompactFinite {F₀ : E → ℂ}
    {S : (D.localCocycle (.inl v)).Extension → ℂ}
    (hFS : D.IsCentrallyCompatible (.inl v) F₀ S) (hF : F₀ ∈ V)
    (x : (D.localCocycle (.inl v)).Extension) : D.placeSection (.inl v) F₀ x S ∈ V := by
  let L : (E → ℂ) →ₗ[ℂ] (E → ℂ) :=
    { toFun := fun F => D.placeSection (.inl v) F x S
      map_add' := fun F G => by funext g; exact add_mul _ _ _
      map_smul' := fun c F => by funext g; exact mul_assoc _ _ _ }
  have : Module.Finite ℂ (FiniteVectors.orbitSpan τ F₀) := hF
  change Module.Finite ℂ (FiniteVectors.orbitSpan τ (D.placeSection (.inl v) F₀ x S))
  refine Submodule.finiteDimensional_of_le (S₂ := (FiniteVectors.orbitSpan τ F₀).map L) ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  refine ⟨_, FiniteVectors.action_mem_orbitSpan τ k F₀, ?_⟩
  obtain ⟨a, _, ha⟩ := k.property
  have hk := mem_localCommutant_of_eq_ofInfinite D v (w := k.val) (x := a) ha.symm
  funext g
  let y := D.splitCommutant (.inl v) g
  let b := D.splitLocal (.inl v) g
  change F₀ (y * D.localEmbedding (.inl v) x * k.val) * S b =
    D.placeSection (.inl v) F₀ x S (g * k.val)
  have h (z) : y * D.localEmbedding (.inl v) z * k.val = y * k.val * D.localEmbedding (.inl v) z := by
    rw [mul_assoc, D.mem_localCommutant.mp hk, ← mul_assoc]
  have hg : g * k.val = y * k.val * D.localEmbedding (.inl v) b := by
    rw [← h b, show y * D.localEmbedding (.inl v) b = g from D.splitCommutant_mul_splitLocal _ _]
  rw [h x, hg, D.placeSection_mul_localEmbedding_eq hFS (mul_mem (D.splitCommutant_mem _ g) hk)]

include hOpen hA in
/-- The finite-place interpolation expansion on the compact-finite part of the star model. -/
theorem exists_sum_rightTranslationIntertwiners_kFinite
    (hΦ : @Continuous _ _ _ Dσ.topology Φ) (hΦs : @Continuous _ _ Dσ.topology _ Φ.symm)
    (hU₁ : ∀ u ∈ kpBorelRadical Dσ hn, Φ.symm u ∈ kpLocalLiftedUnipotent D hA (.inl v))
    (hU₂ : ∀ y ∈ kpLocalLiftedUnipotent D hA (.inl v), Φ y ∈ kpBorelRadical Dσ hn)
    (hH : ∀ z ∈ H (.inl v), ∃ a : P.subgroup,
      ((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) = Φ z)
    (hHP : ∀ a : P.subgroup,
      Φ.symm ((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) ∈ H (.inl v))
    (hchar : ∀ a : P.subgroup,
      (kpBorelHalfModulus Dσ hn a : ℂ) * (P.character a : ℂ) =
        (ω' ⟨_, localEmbedding_mem_kpAdelicLocalProduct D H _ (hHP a)⟩ : ℂ) *
          (borelHalfModulus (kpNumberFieldAdelicProjection D)
            ⟨_, hB (localEmbedding_mem_kpAdelicLocalProduct D H _ (hHP a))⟩ : ℂ))
    (hcent : ∀ z ∈ Subgroup.center (D.localCocycle (.inl v)).Extension, z ∈ H (.inl v))
    {F₀ : D.cocycle.Extension → ℂ}
    (hF₀ : F₀ ∈ borelInducedFunctions (kpNumberFieldAdelicProjection D) U
      (kpAdelicLocalProduct D H) hB ω') (hfin : F₀ ∈ V) :
    letI := Dσ.topology
    ∃ (X : Finset σ.Extension) (T : σ.Extension → ((P.principalSeries hn).obj →ₗ[ℂ]
        (D.cocycle.Extension → ℂ))) (f : σ.Extension → (P.principalSeries hn).obj),
      (∀ x, T x ∈ rightTranslationIntertwiners (P.principalSeries hn).obj.representation
        ((D.localEmbedding (.inl v)).comp Φ.symm.toMonoidHom)
        (borelInducedFunctions (kpNumberFieldAdelicProjection D) U (kpAdelicLocalProduct D H) hB
          ω' ⊓ V)) ∧
      F₀ = ∑ x ∈ X, T x (f x) := by
  let : TopologicalSpace σ.Extension := Dσ.topology
  let : IsTopologicalGroup σ.Extension := Dσ.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := Dσ.nonarchimedeanGroup
  have hF₀' := hF₀
  obtain ⟨-, -, hFl, hFm, hFu⟩ := hF₀'
  have hΩ : ∀ (a : P.subgroup) (e : D.cocycle.Extension),
      F₀ (D.localEmbedding (.inl v) (Φ.symm ((a : leviPreimage (BlockShape.singletons r) σ) :
          σ.Extension)) * e) =
        (kpBorelHalfModulus Dσ hn a : ℂ) * (P.character a : ℂ) * F₀ e := by
    intro a e
    rw [hchar a]
    exact hFm ⟨_, localEmbedding_mem_kpAdelicLocalProduct D H _ (hHP a)⟩ e
  have hU : ∀ u ∈ kpBorelRadical Dσ hn, ∀ e,
      F₀ (D.localEmbedding (.inl v) (Φ.symm u) * e) = F₀ e := fun u hu e =>
    apply_localEmbedding_mul_of_mem_kpLocalLiftedUnipotent D hA U.lift U.isUnipotentLift hFu
      (.inl v) (hU₁ u hu) e
  have hψ : Continuous fun k : σ.Extension => D.localEmbedding (.inl v) (Φ.symm k) :=
    (D.continuous_localEmbedding hOpen (.inl v)).comp hΦs
  have hN : (fun k : σ.Extension => D.localEmbedding (.inl v) (Φ.symm k)) ⁻¹'
      {y | AdelicGL.infinite K r (kpNumberFieldAdelicProjection D y) = 1 →
        ∀ e, F₀ (e * y) = F₀ e} ∈ 𝓝 (1 : σ.Extension) :=
    hψ.continuousAt.preimage_mem_nhds (by simp only [map_one]; exact hFl)
  obtain ⟨K', hK'⟩ := NonarchimedeanGroup.is_nonarchimedean _ hN
  have hK : ∀ k ∈ K', ∀ e, F₀ (e * D.localEmbedding (.inl v) (Φ.symm k)) = F₀ e :=
    fun k hk e => hK' hk (infinite_kpNumberFieldAdelicProjection_localEmbedding D v _) e
  obtain ⟨X, f, hsum⟩ := exists_finset_eq_sum_placeSection hn P F₀ hU hΩ K' hK
  have heq : F₀ = ∑ x ∈ X, placeIntertwiner hn P D (.inl v) Φ F₀ x (f x) := by
    funext g
    rw [hsum g, Finset.sum_apply]
    rfl
  have hcent' : ∀ z ∈ Subgroup.center (D.localCocycle (.inl v)).Extension, ∃ a : P.subgroup,
      ((a : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) = Φ z :=
    fun z hz => hH z (hcent z hz)
  refine ⟨X, placeIntertwiner hn P D (.inl v) Φ F₀, f, fun x => ⟨fun f' => ⟨?_, ?_⟩, fun h f' => ?_⟩, heq⟩
  · exact placeIntertwiner_mem_borelInducedFunctions hn P hOpen hA U hB ω' hΦ hU₂ hH hHP hchar
      hcent hF₀ x f'
  · exact placeSection_mem_infiniteCompactFinite
      (isCentrallyCompatible_scalarValue hn P F₀ hΩ hcent' f') hfin _
  · exact placeIntertwiner_representation hn P F₀
      (isCentrallyCompatible_scalarValue hn P F₀ hΩ hcent') x h f'

end RestrictedProductCocycleData
end Membership

section FinitePlace

open scoped Classical

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "σv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ

set_option hygiene false in
local notation "Φv" => WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "jv" => WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

set_option hygiene false in
local notation "hA₀" =>
  (fun a : rootsOfUnity n K => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

variable (v : HeightOneSpectrum (𝓞 K))
variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
variable (hTor : Function.Injective (typeATorusQuotientProjection r K))
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  {ε : rootsOfUnity n K →* ℂˣ} (hε : Function.Injective ε)

set_option hygiene false in
local notation "σR" => WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor

set_option hygiene false in
local notation "hσR" =>
  WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor

set_option hygiene false in
local notation "𝓕" => kpArchimedeanFiniteEisensteinSections D₀ σR c hOpen hπ hA₀ hσR

set_option maxHeartbeats 900000 in
include hcoeff hε in
/-- The local principal series spans the compact-finite section space via intertwining maps. -/
theorem exists_sum_kpArchimedeanFiniteEisensteinSections {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
    (hω : IsKPEisensteinCharacter D₀ c σR ε ω)
    (Dv : LocalSplitData (projection σv)) (hDv : @IsHomeomorph _ _ _ Dv.topology Φv)
    (P : KPPrincipalSeriesCharacter σv Dv (kpFinitePlaceCoefficientCharacter hζ v ε hε))
    (hP : ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons r) σv))
      (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c), P.centralCharacter z = ω ⟨_, hz⟩)
    {f : (D₀).cocycle.Extension → ℂ} (hf : f ∈ 𝓕 ω) (hf0 : f ≠ 0) :
    letI := Dv.topology
    ∃ (T : (σv).Extension → ((P.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj →ₗ[ℂ]
        ((D₀).cocycle.Extension → ℂ)))
      (x : (σv).Extension → (P.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj)
      (X : Finset (σv).Extension),
      (∀ y, T y ∈ rightTranslationIntertwiners
        (P.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj.representation jv (𝓕 ω)) ∧
      f = ∑ y ∈ X, T y (x y) :=
  letI := Dv.topology
  letI := (D₀).adelicTopology
  (exists_kpStarRealization hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ hε hω hf.1 hf0).elim
    fun H h1 => h1.elim fun hH h2 => h2.elim fun hc' h3 => h3.elim fun ω' h4 => h4.2.elim
    fun e₀ he₀ =>
  (exists_restrict_finite_rightTranslation
    (infiniteCompactPreimage (kpNumberFieldAdelicProjection D₀)) e₀
    (fun F hF g => rightTranslation_mem_kpEisensteinSections D₀ c hOpen hπ hA₀ σR hσR hF g) he₀).elim fun e he => by
  have hΦT := mem_kpLocalTorusPreimage_iff_kpFinitePlaceCoverEquiv hζ c hc ρ hJ s hs v
  have hΦc : Continuous Φv := hDv.continuous
  have hΦs : Continuous (Φv).symm := by
    have h : ((Φv).symm : _ → _) = (hDv.homeomorph Φv).symm := by
      funext y
      apply (Φv).injective
      rw [MulEquiv.apply_symm_apply]
      exact ((hDv.homeomorph Φv).apply_symm_apply y).symm
    rw [h]
    exact (hDv.homeomorph Φv).continuous_symm
  have hB : kpAdelicLocalProduct D₀ H ≤ borelPreimage (kpNumberFieldAdelicProjection D₀) :=
    (kpAdelicLocalProduct_le_kpAdelicTorusPreimage D₀ H hH.1).trans
      (kpAdelicTorusPreimage_le_borelPreimage D₀)
  let P' := starPrincipalSeriesCharacter (Dσ := Dv) (εσ := kpFinitePlaceCoefficientCharacter hζ v ε hε)
    hH hΦT hOpen hΦs ω' h4.1.1 (starCharacter_localEmbedding_inl hζ c hc ρ hJ s hs v hε hω h4.1)
  have hcc : P.centralCharacter = P'.centralCharacter := MonoidHom.ext fun z =>
    (hP z (kpFinitePlaceAdelicEmbedding_center_mem_kpPowerCenterPreimage hζ c hc ρ hJ s hs hcoeff
      v z)).trans (h4.1.2.1 ⟨_, kpFinitePlaceAdelicEmbedding_center_mem_kpPowerCenterPreimage hζ c
        hc ρ hJ s hs hcoeff v z⟩).symm
  have hH' : ∀ z ∈ H (.inl v), ∃ a : P'.subgroup,
      ((a : leviPreimage (BlockShape.singletons r) σv) : (σv).Extension) = Φv z :=
    fun z hz => ⟨⟨⟨Φv z, (hΦT z).mp (hH.1 _ hz)⟩, by
      change (Φv).symm (Φv z) ∈ H _
      rw [MulEquiv.symm_apply_apply]
      exact hz⟩, rfl⟩
  have hchar : ∀ a : P'.subgroup,
      (kpBorelHalfModulus Dv (kpFinitePlace_natCast_ne_zero v) a : ℂ) * (P'.character a : ℂ) =
        (ω' ⟨_, localEmbedding_mem_kpAdelicLocalProduct D₀ H _ a.2⟩ : ℂ) *
          (borelHalfModulus (kpNumberFieldAdelicProjection D₀)
            ⟨_, hB (localEmbedding_mem_kpAdelicLocalProduct D₀ H _ a.2)⟩ : ℂ) :=
    fun a => (congrArg (· * (P'.character a : ℂ)) (kpBorelHalfModulus_eq_borelHalfModulus hζ c hc
      ρ hJ s hs v Dv a.1 _)).trans (mul_comm _ _)
  exact (RestrictedProductCocycleData.exists_sum_rightTranslationIntertwiners_kFinite
    (kpFinitePlace_natCast_ne_zero v) P' hOpen hA₀
    (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σR hA₀ hσR) hB ω' hΦc hΦs
    (fun u hu => kpFinitePlaceCoverEquiv_symm_mem_kpLocalLiftedUnipotent hζ c hc ρ hJ s hs v Dv hu)
    (fun y hy => kpFinitePlaceCoverEquiv_mem_kpBorelRadical hζ c hc ρ hJ s hs v Dv hy) hH'
    (fun a => a.2) hchar (center_le_of_isKPLocalMaximalAbelianFamily hH (.inl v))
    (e ⟨f, hf⟩).2.1 (e ⟨f, hf⟩).2.2).elim fun X h5 => h5.elim fun T' h6 => h6.elim fun x' h7 =>
    (KPPrincipalSeriesCharacter.nonempty_principalSeries_iso (kpFinitePlace_natCast_ne_zero v) P P'
      hcc).elim fun iso =>
    (exists_sum_rightTranslationIntertwiners_transport jv (SmoothRep.equivOfIso iso) e
      (fun F hF g => rightTranslation_mem_kpArchimedeanFiniteEisensteinSections D₀ c hOpen hπ hA₀ σR hσR ω hF
        (h := jv g) (infinite_kpNumberFieldAdelicProjection_localEmbedding D₀ v _))
      (fun F g hF => he F (jv g) hF) X T' x' h7.1 ⟨f, hf⟩ h7.2).elim fun T h8 =>
      h8.elim fun x h9 => ⟨T, x, X, h9⟩

include hcoeff hε in
/-- A span bound for any family containing all the compact-finite local intertwining maps. -/
theorem kpArchimedeanFiniteEisensteinSections_le_iSup_range {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
    (hω : IsKPEisensteinCharacter D₀ c σR ε ω)
    (Dv : LocalSplitData (projection σv)) (hDv : @IsHomeomorph _ _ _ Dv.topology Φv)
    (P : KPPrincipalSeriesCharacter σv Dv (kpFinitePlaceCoefficientCharacter hζ v ε hε))
    (hP : ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons r) σv))
      (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c), P.centralCharacter z = ω ⟨_, hz⟩)
    {S : Set _}
    (hS : letI := Dv.topology
      ∀ T ∈ rightTranslationIntertwiners
        (P.principalSeries (kpFinitePlace_natCast_ne_zero v)).obj.representation jv (𝓕 ω), T ∈ S) :
    ∀ f ∈ 𝓕 ω, f ∈ ⨆ T ∈ S, LinearMap.range T := fun f hf =>
  letI := Dv.topology
  if hf0 : f = 0 then mem_of_eq_zero hf0 else
    (exists_sum_kpArchimedeanFiniteEisensteinSections hζ c hc ρ hJ s hs hcoeff v hTor hOpen hπ hε hω Dv hDv P hP hf
      hf0).elim fun T h1 => h1.elim fun _ h2 => h2.elim fun _ h3 =>
      mem_of_eq_sum_of_forall_mem h3.2 fun y => Submodule.mem_iSup_of_mem (T y)
        (Submodule.mem_iSup_of_mem (hS _ (h3.1 y)) (LinearMap.mem_range_self _ _))


end FinitePlace
end Langlands.KazhdanPatterson
