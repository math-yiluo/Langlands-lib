import Langlands.Covering.KazhdanPatterson.KPExceptionalStarFactorizationAssembly
import Langlands.Covering.KazhdanPatterson.KPContinuousStarCharacter
import Langlands.Covering.KazhdanPatterson.KPStarLongTestTensor
import Langlands.Covering.KazhdanPatterson.KPEisensteinSmallRank

/-! # The exceptional long intertwining factorization -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Filter Set _root_.MeasureTheory NumberField Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical _root_.Topology commutatorElement

attribute [local instance] trivialCoefficientAction

universe u v

set_option hygiene false in
local notation "V" => KTheory.NumberFieldPlace K

section Character

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  {ε : A →* ℂˣ}

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

include hOpen hπ hσ in
private theorem exists_starData_of_eisensteinCharacter
    (hζ : (primitiveRoots n K).Nonempty)
    (hcent : ∀ a ∈ kpPowerCenterPreimage D c, ∀ b ∈ kpAdelicTorusPreimage D, a * b = b * a)
    (hsvn : KPAdelicStoneVonNeumannProperties D c hOpen σ hσ ε)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} (hω : IsKPEisensteinCharacter D c σ ε ω) :
    ∃ ωr : kpRationalPowerCenterSubgroup D c σ →* ℂˣ, IsKPRationalExtension D c σ ω ωr ∧
      ∃ (H : ∀ v, Subgroup (D.localCocycle v).Extension), IsKPLocalMaximalAbelianFamily D H ∧
      ∃ (hC : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H)
        (_hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D)
        (χ : kpAdelicLocalProduct D H →* ℂˣ),
        IsKPStarCharacter D c σ (kpAdelicLocalProduct D H) hC ω χ := by
  obtain ⟨ωr, hωr⟩ := (hsvn ω hω).1
  have hωrc := continuous_kpRationalExtension D c σ hσ hOpen hπ hζ hcent hωr hω.1
  obtain ⟨H, hH, -⟩ := exists_isKPLocalMaximalAbelianFamily D
  have hC := kpPowerCenterPreimage_le_kpAdelicLocalProduct D c hH hcent
  have hT := kpAdelicLocalProduct_le_kpAdelicTorusPreimage D H hH.1
  obtain ⟨χ, hχ⟩ := exists_isKPStarCharacter_of_continuous_rationalExtension
    D c σ hσ hOpen hπ hωr hωrc hH hC
  exact ⟨ωr, hωr, H, hH, hC, hT, χ, hχ⟩

variable (hA : ∀ a : A, a ^ n = 1) (μ : @Measure (Adeles K) (borel (Adeles K)))

private local instance (H : ∀ v, Subgroup (D.localCocycle v).Extension) :
    MeasurableSpace (kpStarQuotient D c σ H) := borel _

local notation "M" => kpPowerCenterPreimage D c
local notation "T" => kpAdelicTorusPreimage D
local notation "S" => kpRationalPowerCenterSubgroup D c σ
local notation "pD" => kpNumberFieldAdelicProjection D
local notation "HD(" H ")" => kpAdelicLocalProduct D H
local notation "w₀" => (Fin.revPerm : Equiv.Perm (Fin r))

set_option maxHeartbeats 1000000 in
private theorem kpExceptionalStarFactorization_smallRank [Subsingleton (Fin r)]
    (hζ : (primitiveRoots n K).Nonempty)
    (hcent : ∀ a ∈ M, ∀ b ∈ T, a * b = b * a)
    (hμ : IsCovolumeOneAdeleHaar μ)
    (hfact : KPFactorizableSectionsProperties D c hOpen hπ hA σ hσ ε)
    (hsvn : KPAdelicStoneVonNeumannProperties D c hOpen σ hσ ε)
    (hdatum : ∀ (ω : M →* ℂˣ), IsKPEisensteinCharacter D c σ ε ω →
      ∀ (ωr : S →* ℂˣ), IsKPRationalExtension D c σ ω ωr →
      ∀ (H : ∀ v, Subgroup (D.localCocycle v).Extension), IsKPLocalMaximalAbelianFamily D H →
      ∀ (hC : M ≤ HD(H)) (_hT : HD(H) ≤ T) (χ : HD(H) →* ℂˣ),
        IsKPStarCharacter D c σ (HD(H)) hC ω χ →
        IsKPTorusStoneVonNeumannDatum pD T S (HD(H)) M (kpCoefficientSubgroup D) ωr χ) :
    KPExceptionalStarFactorizationProperties D c hOpen hπ hA σ hσ ε μ := by
  intro ω l hω hl hExc η hη Λ hΛ
  obtain ⟨ωr, hωr, H, hH, hC, hT, χ, hχ⟩ :=
    exists_starData_of_eisensteinCharacter D c hOpen hπ σ hσ hζ hcent hsvn hω
  obtain ⟨_S, -, ψ, -, -, -, -, hTest⟩ :=
    exists_kpSphericalStarTestTensor D hOpen hπ hA σ hσ μ hμ.1 hω hH hC hT hχ
  obtain ⟨hψ, -, hI⟩ := hTest
  have hψne : ψ ≠ 0 := by
    intro hz
    simp [hz, kpPlaceSetWhittakerIntegral] at hI
  obtain ⟨μ₀, hμ₀, hμ₀inv⟩ := ((hsvn ω hω).2 ωr hωr H hH hC hT χ hχ).2.1
  obtain ⟨e, he⟩ := (hfact ω hω H hH hC hT χ hχ μ₀ hμ₀ hμ₀inv).2.1
  let f := e.symm ⟨ψ, hψ⟩
  have hfavg : kpSectionAverage pD (HD(H)) (kpRationalPowerCenterSubgroup D c σ)
      (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) χ μ₀ f = ψ := by
    rw [← he f, e.apply_symm_apply]
  have hw : w₀ = 1 := by
    apply Equiv.ext
    intro i
    exact Subsingleton.elim _ _
  have hperm : GroupScheme.GeneralLinear.permGL K (1 : Equiv.Perm (Fin r)) = 1 :=
    Units.ext (GroupScheme.GeneralLinear.permMatrix_one K)
  have hconj : IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w₀)) ω ω := by
    rw [hw, hperm, map_one]
    refine ⟨Subgroup.one_mem _, ?_⟩
    change ω = ω.comp (Subgroup.normalizerMonoidHom M 1⁻¹).toMonoidHom
    simp only [inv_one, map_one]
    rfl
  have hM (ν : Fin r → ℂ) :
      kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w₀ (flatBorelFamily pD f ν) ν = f := by
    funext g
    simp only [hw, kpNormalizedIntertwining, inv_one, Equiv.Perm.one_apply,
      borelIntertwiningIntegral_one, flatBorelFamily, borelHeightCharacter_neg, ← mul_assoc,
      inv_mul_cancel₀ (borelHeightCharacter_ne_zero _ _), one_mul]
  have hroots : Finset.univ.filter (fun ij : Fin r × Fin r => ij.1 < ij.2) = ∅ := by
    ext ij
    simp [Subsingleton.elim ij.1 ij.2]
  have hdom (ν : Fin r → ℂ) : IsKPEisensteinDominant (fun i => l i + (ν i).re) := by
    intro i j hij
    have h := congrArg Fin.val (Subsingleton.elim i j)
    omega
  have hψlev := hψ.2.2.1
  have hψlaw := hψ.2.2.2.1
  have d := hdatum ω hω ωr hωr H hH hC hT χ hχ
  refine ⟨f, f.2, flatBorelFamily pD f, isFlatBorelFamily_flatBorelFamily pD f,
    ω, hconj, hω, H, hH, hC, hT, χ, hχ, μ₀, hμ₀, hμ₀inv,
    Set.univ, fun g _ => ψ g, isOpen_univ, isPreconnected_univ, Set.mem_univ _,
    ⟨0, Set.mem_univ _, hdom 0⟩, fun _ => differentiableOn_const _, fun _ _ => hψlaw,
    ?_, Function.ne_iff.mp hψne, ?_⟩
  · intro x
    exact finite_kpRationalStarTorus_support_of_uniform_level D c hOpen hπ σ hσ
      d (Set.univ : Set (Fin r → ℂ)) (fun g _ => ψ g)
      (fun _ _ h g => by simpa only [kpSectionFactor_apply] using hψlaw h g)
      (hψlev.mono fun _ hy hfin _ _ g => hy hfin g) x
  · intro ν _ _
    rw [hM ν]
    refine ⟨f.2, fun _ x => ?_⟩
    rw [hroots, Finset.prod_empty, Finset.prod_empty, hfavg]

end Character

section Cover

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
local notation "hA" => (fun a : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

set_option hygiene false in
local notation "G" => (D₀).cocycle.Extension
set_option hygiene false in
local notation "p" => kpNumberFieldAdelicProjection D₀
set_option hygiene false in
local notation "P₀" => kpPowerCenterPreimage D₀ c

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K (m + 1) →* G)
  (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K (m + 1) γ)
  (ε : rootsOfUnity n K →* ℂˣ)
  (μ : @Measure (Adeles K) (borel (Adeles K)))

private local instance : TopologicalSpace G := (D₀).adelicTopology

set_option maxHeartbeats 850000 in
include hcoeff in
private theorem hasKPExceptionalLongTestTensor
    (hμ : IsCovolumeOneAdeleHaar μ)
    (hsvn : KPAdelicStoneVonNeumannProperties D₀ c hOpen σ hσ ε)
    {ω : P₀ →* ℂˣ} (hω : IsKPEisensteinCharacter D₀ c σ ε ω) :
    HasKPExceptionalLongTestTensor hζ c hc ρ hJ s hs hOpen hπ σ hσ μ ω := by
  have hcent := kpPowerCenterPreimage_commute_of_hcoeff hζ c hc ρ hJ s hs hcoeff
  obtain ⟨-, -, H, hH, hC, hT, χ, hχ⟩ :=
    exists_starData_of_eisensteinCharacter D₀ c hOpen hπ σ hσ hζ hcent hsvn hω
  obtain ⟨S, b, ψ, hS, hL, hb, hbL, hTest⟩ :=
    exists_kpSphericalStarTestTensor D₀ hOpen hπ hA σ hσ μ hμ.1 hω hH hC hT hχ
  obtain ⟨hψ, ⟨⟨F, hF1, hF⟩, hlev⟩, hI⟩ := hTest
  have hψne : ψ ≠ 0 := by
    intro hz
    simp [hz, kpPlaceSetWhittakerIntegral] at hI
  obtain ⟨g, hg⟩ := Function.ne_iff.mp hψne
  obtain ⟨x, rfl⟩ := (D₀).coverMap_surjective g
  refine ⟨H, hH, hC, hT, χ, hχ, S, fun q hq => hS (.inl q) (by simpa using hq),
    fun q hq => hL (.inl q) (by simpa using hq), ψ, F, hψ, ⟨x, hg⟩, hF1, hF, hlev,
    1, b⁻¹, S, by rw [map_inv, hb], ?_, ?_⟩
  · intro q hq
    by_contra hqS
    have hbq : b (.inl q) ∈ (D₀).liftedLevel (.inl q) := hbL _ (by simpa using hqS)
    simp only [kpLongIntertwiningIntegralPlaceSet, Finset.mem_union, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq] at hq
    rcases hq with (hq | hq) | hq
    · exact hqS hq
    · exact hq ((D₀).liftedLevel (.inl q)).one_mem
    · exact hq (((D₀).liftedLevel (.inl q)).inv_mem hbq)
  · rw [map_one, kpPlaceSetNormalizedLongIntertwining_zero_one_eq_trivialJacquet
      hA μ D₀ hOpen hπ σ hσ S hS ψ]
    exact hI

end Cover

set_option maxHeartbeats 1500000 in
/-- The long intertwining integral in the second realization has the completed exceptional
factorization of Kazhdan and Patterson, including the case of the empty root system. -/
theorem kpExceptionalStarFactorization : KPExceptionalStarFactorizationStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε μ hε hμ
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift
    hζ c hc ρ hJ s hs hcoeff hTor
  let exponent (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  change KPExceptionalStarFactorizationProperties D c hOpen hπ exponent σ hσ ε μ
  have hfact : KPFactorizableSectionsProperties D c hOpen hπ exponent σ hσ ε :=
    kpFactorizableSectionsStatement_holds.{u} K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
  have hsvn : KPAdelicStoneVonNeumannProperties D c hOpen σ hσ ε :=
    kpAdelicStoneVonNeumann.{u} K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
  let T := kpAdelicTorusPreimage D
  let S := kpRationalPowerCenterSubgroup D c σ
  have hSmax : T ⊓ Subgroup.centralizer (S : Set D.cocycle.Extension) = S :=
    kpAdelicTorusMaximalAbelian.2 K n hζ r c hc ρ J hJ s hs hcoeff hTor
  by_cases hr : 2 ≤ r
  · cases r with
    | zero => omega
    | succ m =>
      exact kpExceptionalStarFactorizationProperties_of_testTensor hζ c hc ρ hJ s hs hcoeff
        hOpen hπ σ hσ μ ε hε hr hμ hfact hsvn hSmax
        (fun _ hω => hasKPExceptionalLongTestTensor hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ
          ε μ hμ hsvn hω)
  · let _ : Subsingleton (Fin r) := ⟨fun i j => Fin.ext (by omega)⟩
    have hcent := kpPowerCenterPreimage_commute_of_hcoeff hζ c hc ρ hJ s hs hcoeff
    apply kpExceptionalStarFactorization_smallRank D c hOpen hπ σ hσ exponent μ
      hζ hcent hμ hfact hsvn
    intro ω hω ωr hωr H hH hC hT χ hχ
    let := D.adelicTopology
    let := D.adelic_isTopologicalGroup hOpen
    let M := kpPowerCenterPreimage D c
    let Hs := kpAdelicLocalProduct D H
    have hP_local := kpLocalPowerCenterPreimage_le_of_adelic_central D H c hH hcent
    have hHmax : T ⊓ Subgroup.centralizer (Hs : Set D.cocycle.Extension) = Hs :=
      kpAdelicTorusPreimage_inf_centralizer_kpAdelicLocalProduct D H hH
    have hZM := kpCoefficientSubgroup_le_kpPowerCenterPreimage D c
    have hMS : M ≤ S := le_sup_right
    exact {
      S_le := kpRationalPowerCenterSubgroup_le_kpAdelicTorusPreimage D c σ hσ
      H_le := hT
      H_comm := fun _ ha _ hb => kpAdelicLocalProduct_commute D H hH.2.1 ha hb
      H_max := fun x hx hcom => by
        change x ∈ Hs
        rw [← hHmax]
        exact ⟨hx, Subgroup.mem_centralizer_iff.mpr (fun z hz => (hcom z hz).symm)⟩
      S_comm := fun a ha b hb => by
        have ha' : a ∈ T ⊓ Subgroup.centralizer (S : Set D.cocycle.Extension) := hSmax.symm ▸ ha
        exact (Subgroup.mem_centralizer_iff.mp ha'.2 b hb).symm
      S_max := fun x hx hcom => by
        change x ∈ S
        rw [← hSmax]
        exact ⟨hx, Subgroup.mem_centralizer_iff.mpr (fun z hz => (hcom z hz).symm)⟩
      Z_le_S := hZM.trans hMS
      Z_le_H := hZM.trans hC
      Z_finite := kpCoefficientSubgroup_finite D
      Z_central := fun _ hz x _ => kpCoefficientSubgroup_central D hz x
      commutator_mem := fun _ hx _ hy => commutatorElement_mem_kpCoefficientSubgroup D hx hy
      P_le_S := hMS
      P_le_H := hC
      P_central := hcent
      agree := kpRationalExtension_eq_kpStarCharacter hσ hcent hωr hχ
      eq_one_of_mem_Z := fun _ hz => kpStarCharacter_eq_one_of_mem_kpCoefficientSubgroup hε hω hχ hz
      continuous_χ' := hχ.1
      isOpen_H := isOpen_kpAdelicLocalProduct D H hOpen c hH hπ hP_local
      small := kpAdelicTorus_small D hOpen c hπ
      support := kpAdelicTorus_support D c H
        (WeilHilbertSymbol.kpLocalTameTorus_decomposition_of_commutes hζ c hc ρ hJ s hs hcoeff)
        hH hP_local }

end Langlands.KazhdanPatterson
