import Langlands.Covering.KazhdanPatterson.KPExceptionalStarTensorComparison
import Langlands.Covering.KazhdanPatterson.KPStarLongIntertwiningLaws
import Langlands.Covering.KazhdanPatterson.KPStarUniformRationalSupport
import Langlands.Covering.KazhdanPatterson.KPAdelicLongIntertwiningSmoothness
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLocalFactorizationProof
import Langlands.Covering.KazhdanPatterson.KPStarFlatSectionAverage
import Langlands.Covering.KazhdanPatterson.KPStarWeylTransport

/-! # From spherical star data to the completed exceptional factorization -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Filter Set _root_.MeasureTheory NumberField Langlands.Global Langlands.GeneralLinear
open GlobalClassFieldTheory.Reciprocity Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical NNReal _root_.Topology commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

set_option hygiene false in
local notation "V" => KTheory.NumberFieldPlace K

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : V, (typeASteinbergProjection (m + 1) (KTheory.placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup (m + 1) (KTheory.placeCompletion K v)))
  (ρ : ∀ v : V, (typeASteinbergProjection (m + 1) (KTheory.placeCompletion K v)).ker →*
    rootsOfUnity n K)
  {J : ∀ v : V, Subgroup (Matrix.SpecialLinearGroup (Fin (m + 1 + 1))
    (KTheory.placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (m + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : V, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : V) (α : TypeARoot (m + 1 + 1)) (a b : (KTheory.placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "p" => kpNumberFieldAdelicProjection D₀

set_option hygiene false in
local notation "hA" => (fun a : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K (m + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K (m + 1) γ)

set_option hygiene false in
local notation "U" => kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ

local notation "places(" S ")" => Finset.disjSum S (Finset.univ : Finset (NumberField.InfinitePlace K))

local notation "w₀" => (Fin.revPerm : Equiv.Perm (Fin (m + 1)))
local notation "roots₊" => (Finset.univ.filter (fun ij : Fin (m + 1) × Fin (m + 1) =>
  Prod.fst ij < Prod.snd ij))

set_option hygiene false in
local notation "G" => (D₀).cocycle.Extension
local notation "PowerCenter" => kpPowerCenterPreimage D₀ c
local notation "T₀" => kpAdelicTorusPreimage D₀
local notation "S₀" => kpRationalPowerCenterSubgroup D₀ c σ
local notation "Z₀" => kpCoefficientSubgroup D₀
local notation "a₀" => σ (GroupScheme.GeneralLinear.permGL K w₀)
local notation "Hs(" H ")" => kpAdelicLocalProduct D₀ H
local notation "Q(" H ")" => kpStarQuotient D₀ c σ H
local notation "finLevel(" S ")" => (↑places(S) : Set V)

variable (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- Spherical star data with a nonzero restricted long integral at the exceptional point. -/
def HasKPExceptionalLongTestTensor (ω : PowerCenter →* ℂˣ) : Prop :=
  letI := (D₀).adelicTopology
  ∃ (H : ∀ v, Subgroup ((D₀).localCocycle v).Extension), IsKPLocalMaximalAbelianFamily D₀ H ∧
    ∃ (hC : PowerCenter ≤ Hs(H)) (hT : Hs(H) ≤ T₀) (χ : Hs(H) →* ℂˣ),
    IsKPStarCharacter D₀ c σ (Hs(H)) hC ω χ ∧
    ∃ S : Finset (Global.FinitePlace K),
    (∀ q ∉ S, (Sum.inl q : V) ∈ kpNumberFieldTamePlaces n) ∧
    (∀ q ∉ S, (D₀).liftedLevel (.inl q) ⊓ kpLocalTorusPreimage D₀ (.inl q) ≤ H (.inl q)) ∧
    ∃ (ψ : G → ℂ) (P : ∀ v, ((D₀).localCocycle v).Extension → ℂ),
    ψ ∈ borelInducedFunctions p U (Hs(H)) (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D₀)) χ ∧
    (∃ x : (D₀).RestrictedLocalCovers, ψ ((D₀).coverMap x) ≠ 0) ∧
    (∀ v ∉ places(S), ∀ z ∈ (D₀).liftedLevel v, P v z = 1) ∧
    (∀ x : (D₀).RestrictedLocalCovers, ψ ((D₀).coverMap x) = ∏ᶠ v, P v (x v)) ∧
    (∀ y ∈ (D₀).liftedLevelAway finLevel(S), ∀ g, ψ (g * y) = ψ g) ∧
    ∃ (x xb : (D₀).RestrictedLocalCovers) (S' : Finset (Global.FinitePlace K)),
    (D₀).coverMap xb = a₀⁻¹ ∧ kpLongIntertwiningIntegralPlaceSet D₀ S x xb ⊆ S' ∧
    kpPlaceSetNormalizedLongIntertwining D₀ hOpen hπ hA σ hσ μ S' ψ 0 ((D₀).coverMap x) ≠ 0

private local instance exceptionalStarCoverTopology : TopologicalSpace G := (D₀).adelicTopology
private local instance exceptionalStarQuotientMeasurableSpace
    (H : ∀ v, Subgroup ((D₀).localCocycle v).Extension) :
    MeasurableSpace (Q(H)) := borel _

variable (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

include hcoeff hε hOpen hπ hσ in
private theorem kpStarTorusDatum
    (hSmax : T₀ ⊓ Subgroup.centralizer (S₀ : Set G) = S₀)
    {ω : PowerCenter →* ℂˣ} (hω : IsKPEisensteinCharacter D₀ c σ ε ω)
    {ωr : S₀ →* ℂˣ} (hωr : IsKPRationalExtension D₀ c σ ω ωr)
    {H : ∀ v, Subgroup ((D₀).localCocycle v).Extension} (hH : IsKPLocalMaximalAbelianFamily D₀ H)
    (hC : PowerCenter ≤ Hs(H)) (hT : Hs(H) ≤ T₀) {χ : Hs(H) →* ℂˣ}
    (hχ : IsKPStarCharacter D₀ c σ (Hs(H)) hC ω χ) :
    IsKPTorusStoneVonNeumannDatum p T₀ S₀ (Hs(H)) PowerCenter Z₀ ωr χ := by
  let := (D₀).adelic_isTopologicalGroup hOpen
  have hCen := kpPowerCenterPreimage_commute_of_hcoeff hζ c hc ρ hJ s hs hcoeff
  have hP_local := kpLocalPowerCenterPreimage_le_of_adelic_central D₀ H c hH hCen
  have hHmax := kpAdelicTorusPreimage_inf_centralizer_kpAdelicLocalProduct D₀ H hH
  have hZP := kpCoefficientSubgroup_le_kpPowerCenterPreimage D₀ c
  have hPS : PowerCenter ≤ S₀ := le_sup_right
  exact {
    S_le := kpRationalPowerCenterSubgroup_le_kpAdelicTorusPreimage D₀ c σ hσ
    H_le := hT
    H_comm := fun _ ha _ hb => kpAdelicLocalProduct_commute D₀ H hH.2.1 ha hb
    H_max := fun x hx hcom => by
      rw [← hHmax]
      exact ⟨hx, Subgroup.mem_centralizer_iff.mpr (fun z hz => (hcom z hz).symm)⟩
    S_comm := fun a ha b hb => by
      have ha' : a ∈ T₀ ⊓ Subgroup.centralizer (S₀ : Set G) := hSmax.symm ▸ ha
      exact (Subgroup.mem_centralizer_iff.mp ha'.2 b hb).symm
    S_max := fun x hx hcom => by
      rw [← hSmax]
      exact ⟨hx, Subgroup.mem_centralizer_iff.mpr (fun z hz => (hcom z hz).symm)⟩
    Z_le_S := hZP.trans hPS
    Z_le_H := hZP.trans hC
    Z_finite := kpCoefficientSubgroup_finite D₀
    Z_central := fun _ hz x _ => kpCoefficientSubgroup_central D₀ hz x
    commutator_mem := fun _ hx _ hy => commutatorElement_mem_kpCoefficientSubgroup D₀ hx hy
    P_le_S := hPS
    P_le_H := hC
    P_central := hCen
    agree := kpRationalExtension_eq_kpStarCharacter hσ hCen hωr hχ
    eq_one_of_mem_Z := fun _ hz => kpStarCharacter_eq_one_of_mem_kpCoefficientSubgroup hε hω hχ hz
    continuous_χ' := hχ.1
    isOpen_H := isOpen_kpAdelicLocalProduct D₀ H hOpen c hH hπ hP_local
    small := kpAdelicTorus_small D₀ hOpen c hπ
    support := kpAdelicTorus_support D₀ c H
      (WeilHilbertSymbol.kpLocalTameTorus_decomposition_of_commutes hζ c hc ρ hJ s hs hcoeff)
      hH hP_local }

set_option maxHeartbeats 1500000 in
include hcoeff hε in
/-- The test tensor criterion for the exceptional long factorization in rank at least two. -/
theorem kpExceptionalStarFactorizationProperties_of_testTensor
    (hr : 2 ≤ m + 1) (hμ : IsCovolumeOneAdeleHaar μ)
    (hfact : KPFactorizableSectionsProperties D₀ c hOpen hπ hA σ hσ ε)
    (hsvn : KPAdelicStoneVonNeumannProperties D₀ c hOpen σ hσ ε)
    (hSmax : T₀ ⊓ Subgroup.centralizer (S₀ : Set G) = S₀)
    (htest : ∀ ω : PowerCenter →* ℂˣ, IsKPEisensteinCharacter D₀ c σ ε ω →
      HasKPExceptionalLongTestTensor hζ c hc ρ hJ s hs hOpen hπ σ hσ μ ω) :
    KPExceptionalStarFactorizationProperties D₀ c hOpen hπ hA σ hσ ε μ := by
  let := (D₀).adelic_isTopologicalGroup hOpen
  intro ω l hω hl hExc η hη Λ hΛ
  obtain ⟨H, hH, hC, hT, χ, hχ, S, hS, hLH, ψ, P, hψ, hψ₀, hP, hprod, hlev,
    x₀, xb, S', hxb, hS', hnz⟩ := htest ω hω
  obtain ⟨E, hE, hEne, ⟨B, hcomp⟩, hreg⟩ :=
    exists_kpExceptionalStarTensorLongComparison hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ
      hr H hH hC hT ε hε ω hω hExc χ hχ hl η hη Λ hΛ S hS hLH ψ P hψ hψ₀ hP hprod hlev μ hμ
  have hla : StrictAnti l := by
    intro i j hij
    have hgap := hExc.natCast_mul_sub_eq hl hij.le
    have hpos : 0 < (j.val : ℝ) - i.val := sub_pos.mpr (by exact_mod_cast hij)
    exact sub_pos.mp (pos_of_mul_pos_right (hgap ▸ hpos) (Nat.cast_nonneg n))
  let Ω := kpExceptionalIntertwiningChamber l
  have hzero : (0 : Fin (m + 1) → ℂ) ∈ Ω := by simpa [Ω, kpExceptionalIntertwiningChamber] using hla
  obtain ⟨ν₀, hν₀⟩ := nonempty_kpLongIntertwiningComparisonSet hla n B
  obtain ⟨ωr, hωr⟩ := (hsvn ω hω).1
  obtain ⟨μ₀, hμ₀, hμ₀inv⟩ := ((hsvn ω hω).2 ωr hωr H hH hC hT χ hχ).2.1
  obtain ⟨e, he⟩ := (hfact ω hω H hH hC hT χ hχ μ₀ hμ₀ hμ₀inv).2.1
  let f := e.symm ⟨ψ, hψ⟩
  have hfavg : kpSectionAverage p (Hs(H)) S₀ (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D₀))
      χ μ₀ f = ψ := by
    rw [← he f, e.apply_symm_apply]
  let ω₁ := kpEisensteinWeylCharacter D₀ c σ hσ w₀ ω
  have hωw : IsConjugateCharacter a₀ ω ω₁ :=
    (isConjugateCharacter_iff_kpEisensteinWeylCharacter D₀ c σ hσ w₀ ω ω₁).mpr rfl
  have hω₁ := IsKPEisensteinCharacter.weyl D₀ c σ hσ hOpen hω w₀
  obtain ⟨H', hH', hHw⟩ := exists_kpAdelicLocalProduct_weyl D₀ σ hσ w₀ hH
  have hcent := kpPowerCenterPreimage_commute_of_hcoeff hζ c hc ρ hJ s hs hcoeff
  have hC' := kpPowerCenterPreimage_le_kpAdelicLocalProduct D₀ c hH' hcent
  have hT' := kpAdelicLocalProduct_le_kpAdelicTorusPreimage D₀ H' hH'.1
  have hCw : PowerCenter ≤ (Hs(H)).map (MulAut.conj a₀).toMonoidHom := hHw ▸ hC'
  let ew := MulEquiv.subgroupCongr hHw
  let χ' := (kpStarWeylCharacter D₀ σ w₀ χ).comp ew.toMonoidHom
  have hχw := IsKPStarCharacter.weyl D₀ σ w₀ c hOpen (hc' := hCw) hχ hωw
  have hew : Continuous ew := continuous_subtype_val.subtype_mk _
  have hχ' : IsKPStarCharacter D₀ c σ (Hs(H')) hC' ω₁ χ' :=
    ⟨hχw.1.comp hew, fun m => hχw.2.1 m, fun t h ht => hχw.2.2 t (ew h) ht⟩
  have hχeq (h : Hs(H)) (h' : Hs(H'))
      (hh' : (h' : G) = a₀ * h * a₀⁻¹) : χ' h' = χ h :=
    kpStarWeylCharacter_apply_eq D₀ σ w₀ χ h (ew h') hh'
  obtain ⟨ωr', hωr'⟩ := (hsvn ω₁ hω₁).1
  obtain ⟨μ₁, hμ₁, hμ₁inv⟩ := ((hsvn ω₁ hω₁).2 ωr' hωr' H' hH' hC' hT' χ' hχ').2.1
  have d := kpStarTorusDatum hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε hε
    hSmax hω₁ hωr' hH' hC' hT' hχ'
  let I (x : G) (ν : Fin (m + 1) → ℂ) :=
    kpNormalizedIntertwining D₀ hOpen hπ hA σ hσ μ w₀ (flatBorelFamily p ψ ν) ν x
  have hconj (h' : Hs(H')) : ∃ h : Hs(H),
      a₀⁻¹ * (h' : G) * a₀ = h ∧ χ' h' = χ h := by
    have hm : (h' : G) ∈ (Hs(H)).map (MulAut.conj a₀).toMonoidHom :=
      (ew h').2
    obtain ⟨h, hh, heq⟩ := Subgroup.mem_map.mp hm
    have heq' : (h' : G) = a₀ * h * a₀⁻¹ := heq.symm
    exact ⟨⟨h, hh⟩, by rw [heq']; group, hχeq ⟨h, hh⟩ h' heq'⟩
  obtain ⟨-, -, hψlev, hψlaw⟩ := (mem_borelInducedFunctions p U _ _ _ _).mp hψ
  have hElaw (ν : Fin (m + 1) → ℂ) (hν : ν ∈ Ω) (h : Hs(H')) (x : G) :
      E ((h : G) * x) ν =
        kpSectionFactor p (Hs(H')) (hT'.trans (kpAdelicTorusPreimage_le_borelPreimage D₀)) χ' h * E x ν := by
    apply eqOn_kpLongIntertwiningGlobalFactor_of_law hla n B (M := I) hE hcomp _ _ _ ?_ hν
    intro η _
    exact (isBorelInducedLaw_kpNormalizedIntertwining_of_weyl D₀ hOpen hπ hA σ hσ
      μ hμ w₀ hT hT' hconj hψlaw η).1 h x
  have hEright : ∀ᶠ y in 𝓝 (1 : G), AdelicGL.infinite K (m + 1) (p y) = 1 →
      ∀ ν ∈ Ω, ∀ g, E (g * y) ν = E g ν := by
    filter_upwards [kpNormalizedIntertwining_uniform_right_level D₀ hOpen hπ hA σ hσ μ w₀ hψlev]
      with y hy hyinf ν hν x
    have heq := eqOn_kpLongIntertwiningGlobalFactor_of_law hla n B (M := I) hE hcomp
      (x * y) x 1 (fun η _ => by simpa only [one_mul] using hy hyinf η x) hν
    simpa only [one_mul] using heq
  refine ⟨f, f.2, flatBorelFamily p f, isFlatBorelFamily_flatBorelFamily p f,
    ω₁, hωw, hω₁, H', hH', hC', hT', χ', hχ', μ₁, hμ₁, hμ₁inv, Ω, E,
    isOpen_kpExceptionalIntertwiningChamber l, (convex_kpExceptionalIntertwiningChamber l).isPreconnected,
    hzero, ⟨ν₀, kpEisensteinConvergenceSet_subset_kpExceptionalIntertwiningChamber l hν₀.1, hν₀.1⟩,
    hE, hElaw, finite_kpRationalStarTorus_support_of_uniform_level D₀ c hOpen hπ σ hσ d Ω E hElaw hEright,
    ⟨(D₀).coverMap x₀, (hEne x₀ xb hxb S' hS' 0 hzero).mpr hnz⟩, ?_⟩
  intro ν hν hdom
  have hsmooth := isArchimedeanSmooth_kpNormalizedLongIntertwining D₀ c hOpen hπ hA σ hσ μ
    hμ hω hl f.2 ν hdom
  refine ⟨kpNormalizedIntertwining_mem_kpEisensteinSections_of_isArchimedeanSmooth
    D₀ c hOpen hπ hA σ hσ μ hμ w₀ hωw f.2 (isFlatBorelFamily_flatBorelFamily p f) ν hsmooth,
    fun hregular x => ?_⟩
  have heq := kpNormalizedIntertwining_kpSectionAverage D₀ c hOpen hπ σ hσ hA H
    hfact hω hl hH hC hT χ hχ μ₀ hμ₀ hμ₀inv w₀ (Hs(H')) hHw hT' χ' hχeq
    μ₁ hμ₁ hμ₁inv μ hμ f.2 ν hdom
  rw [hfavg] at heq
  rw [← heq]
  exact hreg ν hdom hregular x

end Langlands.KazhdanPatterson

