import Batteries.Tactic.OpenPrivate
import Langlands.Covering.KazhdanPatterson.KPThetaLocalExpansion
import Langlands.Covering.KazhdanPatterson.KPThetaTensorInterpolation
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteSphericalLine
import Langlands.Covering.KazhdanPatterson.KPLocalSplitDataOfTopology

/-! # Interpolation in the star realization of the section space -/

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

open private finite_image_of_translate from Langlands.Covering.KazhdanPatterson.KPPlaceSplitKFinite
namespace TensorInterpolation
open _root_.Topology
open scoped Classical

section Transport

variable {X : Type*} [Group X] (C : Subgroup X) {W₀ W : Submodule ℂ (X → ℂ)}

local notation "R" => Whittaker.rightTranslation ℂ X
set_option hygiene false in
local notation "V" => (FiniteVectors.subrepresentation ((R).comp C.subtype)).toSubmodule

theorem restrict_average (e : W₀ ≃ₗ[ℂ] W)
    (hW₀ : ∀ F ∈ W₀, ∀ g, R g F ∈ W₀)
    (he : ∀ (F : W₀) (g : X) (hF : R g F ∈ W₀), (e ⟨_, hF⟩ : X → ℂ) = R g (e F)) :
    ∃ e' : (W₀ ⊓ V : Submodule ℂ (X → ℂ)) ≃ₗ[ℂ] (W ⊓ V : Submodule ℂ (X → ℂ)),
      (∀ F, (e' F).val = (e ⟨F.val, F.property.1⟩).val) ∧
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
              (map_smul e a ⟨f.val, f.2.1⟩)) }, fun _ => rfl, fun F g hF => he ⟨_, F.2.1⟩ g hF.1⟩

end Transport

section Model

variable {K : Type u} [Field K] [NumberField K] {n r : ℕ}
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) (rootsOfUnity n K))
  (S : Finset (HeightOneSpectrum (𝓞 K)))
  {G P : S → Type*} [∀ i, Group (G i)] [∀ i, AddCommGroup (P i)] [∀ i, Module ℂ (P i)]
  {W₀ W : Submodule ℂ (D.cocycle.Extension → ℂ)} (e : W₀ ≃ₗ[ℂ] W)
  {Φ : ∀ i : S, (D.localCocycle (.inl i.val)).Extension ≃* G i}
  {π : ∀ i, Representation ℂ (G i) (P i)} (X : ∀ i, Expansion W (Φ i) (π i))

local notation "E" => D.cocycle.Extension
local notation "B" => D.RestrictedLocalCovers

/-- The selected coordinates give a model of the original space when evaluated after
transport through the star average. -/
def starModel : Model W₀ B G P where
  ev x b := (LinearMap.proj (D.coverMap (slots D S (fun i => (Φ i).symm) x b))).comp
    (W.subtype.comp e.toLinearMap)
  val i := (X i).val
  sep f g h := by
    apply e.injective
    apply Subtype.ext
    funext y
    obtain ⟨x,b,rfl⟩ := slots_surj D S (fun i => (Φ i).symm) y
    exact h x b
  replace i f q p := by
    obtain ⟨T, ht, -⟩ := (X i).parts _ (e f).2
    refine ⟨e.symm (T q p), fun x b => ?_⟩
    change (e (e.symm (T q p))).val _ = (e f).val _ * _
    rw [LinearEquiv.apply_symm_apply, ht, slots_at D S _ x b i, MulEquiv.apply_symm_apply]
    let := Classical.decEq (↥S)
    refine congrArg (· * _) (congrArg (e f).val (congrArg D.coverMap ?_))
    exact (slots_update D S (fun j => (Φ j).symm) x b i q).symm
  expand i f Z h := by
    obtain ⟨T, ht, s, p, hp⟩ := (X i).parts _ (e f).2
    have heq : e f = ∑ q ∈ s, T q (p q) := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum] using hp
    rw [← e.symm_apply_apply f, heq, map_sum]
    apply Submodule.sum_mem
    intro q _
    apply h q (p q)
    intro x b
    change (e (e.symm (T q (p q)))).val _ = (e f).val _ * _
    rw [LinearEquiv.apply_symm_apply, ht, slots_at D S _ x b i, MulEquiv.apply_symm_apply]
    let := Classical.decEq (↥S)
    refine congrArg (· * _) (congrArg (e f).val (congrArg D.coverMap ?_))
    exact (slots_update D S (fun j => (Φ j).symm) x b i q).symm

local notation "R" => Whittaker.rightTranslation ℂ E

/-- Coordinatewise action on evaluations recovers right translation on the original space. -/
theorem starModel_action [DecidableEq (↥S)] (he : ∀ (f : W₀) (g : E) (hf : R g f ∈ W₀),
      (e ⟨_, hf⟩).val = R g (e f)) (i : S) (a : G i) (f g : W₀)
    (hf : R (D.localEmbedding (.inl i.val) ((Φ i).symm a)) f ∈ W₀)
    (h : ∀ x b, (starModel D S e X).ev x b g =
      (starModel D S e X).ev (Function.update x i (x i * a)) b f) :
    g.val = R (D.localEmbedding (.inl i.val) ((Φ i).symm a)) f := by
  suffices g = ⟨_, hf⟩ from congrArg Subtype.val this
  apply e.injective
  apply Subtype.ext
  rw [he]
  funext y
  obtain ⟨x,b,rfl⟩ := slots_surj D S (fun i => (Φ i).symm) y
  exact (h x b).trans (congrArg (e f).val (slots_mul D S (fun i => (Φ i).symm) x b i a))

end Model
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

set_option hygiene false in
local notation "E" => (D₀).cocycle.Extension
set_option hygiene false in
local notation "B" => (D₀).RestrictedLocalCovers
set_option hygiene false in
local notation "p₀" => kpNumberFieldAdelicProjection D₀
set_option hygiene false in
local notation "C" => infiniteCompactPreimage p₀
set_option hygiene false in
local notation "R" => Whittaker.rightTranslation ℂ E
set_option hygiene false in
local notation "V" => (FiniteVectors.subrepresentation ((R).comp (C).subtype)).toSubmodule
set_option hygiene false in
local notation "U₀" => kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σR hA₀ hσR
set_option hygiene false in
local notation "F" => Set.range (Sum.inl : HeightOneSpectrum (𝓞 K) → KTheory.NumberFieldPlace K)

/-- The compact-finite part of the star-induced space. -/
def starSpace {H : ∀ w, Subgroup ((D₀).localCocycle w).Extension}
    (hH : IsKPLocalMaximalAbelianFamily D₀ H) (ω' : kpAdelicLocalProduct D₀ H →* ℂˣ) :
    Submodule ℂ (E → ℂ) :=
  letI := (D₀).adelicTopology
  borelInducedFunctions p₀ U₀ (kpAdelicLocalProduct D₀ H)
    ((kpAdelicLocalProduct_le_kpAdelicTorusPreimage D₀ H hH.1).trans
      (kpAdelicTorusPreimage_le_borelPreimage D₀)) ω' ⊓ V

set_option hygiene false in
local notation "W" => starSpace hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ

set_option maxHeartbeats 1400000 in
include hcoeff hε in
/-- A single star isomorphism preserves all prescribed infinite factors on the
compact-finite sections. -/
theorem exists_star [IsTotallyComplex K] {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
    (hω : IsKPEisensteinCharacter D₀ c σR ε ω) {f : E → ℂ} (hf : f ∈ 𝓕 ω) (hf0 : f ≠ 0) :
    letI := (D₀).adelicTopology
    ∃ (H : ∀ w, Subgroup ((D₀).localCocycle w).Extension) (hH : IsKPLocalMaximalAbelianFamily D₀ H)
      (hc' : kpPowerCenterPreimage D₀ c ≤ kpAdelicLocalProduct D₀ H)
      (ω' : kpAdelicLocalProduct D₀ H →* ℂˣ),
      IsKPStarCharacter D₀ c σR (kpAdelicLocalProduct D₀ H) hc' ω ω' ∧
      ∃ e : 𝓕 ω ≃ₗ[ℂ] W hH ω',
        (∀ (g : 𝓕 ω) (y : E) (hg : R y g ∈ 𝓕 ω), (e ⟨_,hg⟩).val = R y (e g)) ∧
        ∀ (a : E → ℂ) (g : 𝓕 ω), HasKPInfiniteFactor D₀ a g →
          ∃ b : B → ℂ, ∀ x : B, (e g).val ((D₀).coverMap x) =
            b ((D₀).restrictIn F x) * a ((D₀).coverMap ((D₀).restrictIn Fᶜ x)) := by
  let _ := (D₀).adelicTopology
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.mp hf0
  have hcent := kpPowerCenterPreimage_commute_of_hcoeff hζ c hc ρ hJ s hs hcoeff
  obtain ⟨H, hH, -⟩ := exists_isKPLocalMaximalAbelianFamily (K := K) (n := n) (r := r) D₀
  have hc' := kpPowerCenterPreimage_le_kpAdelicLocalProduct D₀ c hH hcent
  have hT := kpAdelicLocalProduct_le_kpAdelicTorusPreimage D₀ H hH.1
  have hSvN : KPAdelicStoneVonNeumannProperties D₀ c hOpen σR hσR ε :=
    kpAdelicStoneVonNeumann.{u} K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
  obtain ⟨ω₀, hω₀⟩ := (hSvN ω hω).1
  obtain ⟨ω', hω'⟩ := exists_isKPStarCharacter D₀ c hOpen hπ hA₀ σR hσR hcent hω₀ hH hc' hf.1 hg₀
  obtain ⟨-, ⟨μs, hμs1, hμs2⟩, -⟩ := (hSvN ω hω).2 ω₀ hω₀ H hH hc' hT ω' hω'
  have hFS : KPFactorizableSectionsProperties D₀ c hOpen hπ hA₀ σR hσR ε :=
    kpFactorizableSectionsStatement_holds.{u} K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
  obtain ⟨-, ⟨e, he⟩, hR, -⟩ := hFS ω hω H hH hc' hT ω' hω' μs hμs1 hμs2
  obtain ⟨e', he', hr⟩ := restrict_average C e
    (fun g hg y => rightTranslation_mem_kpEisensteinSections D₀ c hOpen hπ hA₀ σR hσR hg y)
    (fun g y hg => by
      funext x
      rw [he]
      exact (hR _ y x).trans (congrFun (he g) (x * y)).symm)
  refine ⟨H, hH, hc', ω', hω', e', hr, ?_⟩
  intro a g ha
  have hcov : ∀ h ∈ kpPowerCenterPreimage D₀ c, ∃ d : ℂ, ∀ x, g.val (h * x) = d * g.val x :=
    fun h hh => ⟨_, g.2.1.1.2.2.2.1 ⟨h,hh⟩⟩
  let : MeasurableSpace (kpStarQuotient D₀ c σR H) := borel _
  have hb := average_factor D₀ c hH (kpRationalPowerCenterSubgroup D₀ c σR)
    (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D₀)) ω' μs ha hcov
  obtain ⟨b,hb⟩ := hb
  refine ⟨b, fun x => ?_⟩
  exact (congrFun ((he' g).trans (he _)) _).trans (hb x)

variable {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} (hω : IsKPEisensteinCharacter D₀ c σR ε ω)
  {H : ∀ w, Subgroup ((D₀).localCocycle w).Extension} (hH : IsKPLocalMaximalAbelianFamily D₀ H)
  {hc' : kpPowerCenterPreimage D₀ c ≤ kpAdelicLocalProduct D₀ H}
  {ω' : kpAdelicLocalProduct D₀ H →* ℂˣ}
  (hω' : IsKPStarCharacter D₀ c σR (kpAdelicLocalProduct D₀ H) hc' ω ω')

set_option hygiene false in
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v ε hε
set_option hygiene false in
local notation "hnv" => kpFinitePlace_natCast_ne_zero v

set_option maxHeartbeats 1400000 in
include hω hω' in
private theorem star_expansion (Dv : LocalSplitData (projection σv))
    (hDv : @IsHomeomorph _ _ _ Dv.topology Φv) :
    letI := Dv.topology
    ∃ P' : KPPrincipalSeriesCharacter σv Dv εv,
      (∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons r) σv))
        (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c), P'.centralCharacter z = ω ⟨_, hz⟩) ∧
      Nonempty (Expansion (W hH ω') Φv (P'.principalSeries hnv).obj.representation) := by
  let := Dv.topology
  let := (D₀).adelicTopology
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
    hH hΦT hOpen hΦs ω' hω'.1 (starCharacter_localEmbedding_inl hζ c hc ρ hJ s hs v hε hω hω')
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
  refine ⟨P', fun z hz => hω'.2.1 ⟨_,hz⟩, ?_⟩
  exact nonempty_expansion
    (kpFinitePlace_natCast_ne_zero v) P' hOpen hA₀
    (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σR hA₀ hσR) hB ω' hΦc hΦs
    (fun u hu => kpFinitePlaceCoverEquiv_symm_mem_kpLocalLiftedUnipotent hζ c hc ρ hJ s hs v Dv hu)
    (fun y hy => kpFinitePlaceCoverEquiv_mem_kpBorelRadical hζ c hc ρ hJ s hs v Dv hy) hH'
    (fun a => a.2) hchar (center_le_of_isKPLocalMaximalAbelianFamily hH (.inl v))

set_option maxHeartbeats 1000000 in
include hω hω' in
/-- At a selected place interpolate using any realization with the prescribed center. -/
theorem selected_expansion (Dv : LocalSplitData (projection σv))
    (hDv : @IsHomeomorph _ _ _ Dv.topology Φv)
    (P : KPPrincipalSeriesCharacter σv Dv εv)
    (hP : ∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons r) σv))
      (hz : jv z.1.1 ∈ kpPowerCenterPreimage D₀ c), P.centralCharacter z = ω ⟨_, hz⟩) :
    letI := Dv.topology
    Nonempty (Expansion (W hH ω') Φv (P.principalSeries hnv).obj.representation) := by
  let := Dv.topology
  obtain ⟨P', hP', ⟨X⟩⟩ := star_expansion hζ c hc ρ hJ s hs hcoeff v hTor hOpen hπ hε hω hH hω' Dv hDv
  have hcc : P.centralCharacter = P'.centralCharacter := MonoidHom.ext fun z => by
    have hz := kpFinitePlaceAdelicEmbedding_center_mem_kpPowerCenterPreimage hζ c hc ρ hJ s hs hcoeff v z
    exact (hP z hz).trans (hP' z hz).symm
  obtain ⟨iso⟩ := KPPrincipalSeriesCharacter.nonempty_principalSeries_iso hnv P P' hcc
  let e := SmoothRep.equivOfIso iso
  exact ⟨X.transport e.toLinearEquiv
    (fun g x => Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x)⟩

set_option hygiene false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
set_option hygiene false in
local notation "Hᵥ" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
include hω hω' hε in
/-- At a tame place the level-fixed sections satisfy the swap identity. -/
theorem tame_swap (hr : 0 < r) (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n)
    {f g : E → ℂ} (hf : f ∈ W hH ω') (hg : g ∈ W hH ω')
    (hl : ∀ k ∈ (D₀).liftedLevel (.inl v), ∀ x, f (x * (D₀).localEmbedding (.inl v) k) = f x)
    (hl' : ∀ k ∈ (D₀).liftedLevel (.inl v), ∀ x, g (x * (D₀).localEmbedding (.inl v) k) = g x)
    (x y : B) :
    f ((D₀).coverMap x) * g ((D₀).coverMap y) =
      f ((D₀).coverMap ((D₀).replaceAt x (.inl v) (y (.inl v)))) *
      g ((D₀).coverMap ((D₀).replaceAt y (.inl v) (x (.inl v)))) := by
  obtain ⟨Dv, hDv⟩ := exists_kpFinitePlaceLocalSplitData_isHomeomorph hζ c hc ρ hJ s hs v (hπ _)
  obtain ⟨Q, -, ⟨X⟩⟩ := star_expansion hζ c hc ρ hJ s hs hcoeff v hTor hOpen hπ hε hω hH hω' Dv hDv
  refine X.swap ?_ hf hg hl hl' x y
  let := Dv.topology
  let D' := WeilHilbertSymbol.kpFinitePlaceIntegralSplitData hζ v c hc ρ hJ s hs hv
  let e := WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
  have hD' : IsKPNormalizedIntegralSplitData σv D' hnv :=
    WeilHilbertSymbol.isKPNormalizedIntegralSplitData_kpFinitePlaceIntegralSplitData
      hζ v c hc ρ hJ s hs hv
  have hA := kpFinitePlace_rootsOfUnity_pow (n := n) v
  have ht : Dv.topology = D'.topology :=
    LocalSplitData.topology_eq_of_powerMapOpenAtOne
      (localFieldPowerMapOpenAtOne_generalLinear n hnv r)
      (σv).ker_projection_le_center ((σv).ker_projection_pow n hA) Dv D'
  have hσ : ∀ t u : Fin r → Fᵥˣ,
      σv (diagonalUnits t, diagonalUnits u) = torusPairing Hᵥ c t u :=
    WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v
  have hmax := isMaximalCommutative_kpTameInducingSubgroup σv Hᵥ c hσ
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (Or.inr rfl)
    (natCast_residue_finitePlaceCompletion_ne_zero v hv)
  have hline := eq_smul_of_fixed_normalizedIntegral_of_topology_eq σv Dv hnv Hᵥ c hA hσ
    (kpFinitePlaceHilbertPairing_swap hζ v) (WeilHilbertSymbol.kpFinitePlaceHilbertPairing_radical hζ v)
    hmax hr εv Q D' ht hD'
  have hlevel : D'.lift.range = ((D₀).liftedLevel (.inl v)).map e.toMonoidHom :=
    WeilHilbertSymbol.kpFinitePlaceIntegralSplitData_lift_range hζ v c hc ρ hJ s hs hv
  intro p q hp hfp hfq
  apply hline p q hp <;> rw [hlevel]
  · rintro _ ⟨k,hk,rfl⟩
    exact hfp k hk
  · rintro _ ⟨k,hk,rfl⟩
    exact hfq k hk

end TensorInterpolation
end Langlands.KazhdanPatterson
