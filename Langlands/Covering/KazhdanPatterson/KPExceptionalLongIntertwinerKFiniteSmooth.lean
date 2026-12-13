import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerKFiniteStar
import Langlands.Covering.KazhdanPatterson.KPRootPowerHeckeExistence

/-! # A smooth witness for nonvanishing of the normalized long operator -/

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson
namespace LongKFinite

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
/-- The long permutation is trivial in ranks zero and one. -/
theorem smooth_smallRank [Subsingleton (Fin r)]
    (hζ : (primitiveRoots n K).Nonempty)
    (hcent : ∀ a ∈ M, ∀ b ∈ T, a * b = b * a)
    (hμ : IsCovolumeOneAdeleHaar μ)
    (hfact : KPFactorizableSectionsProperties D c hOpen hπ hA σ hσ ε)
    (hsvn : KPAdelicStoneVonNeumannProperties D c hOpen σ hσ ε)
    {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
    (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
    {ω : M →* ℂˣ} {l : Fin r → ℝ} (hω : IsKPEisensteinCharacter D c σ ε ω)
    (hl : IsKPEisensteinExponent D c ω l) :
    ∃ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, N w₀ (flatBorelFamily pD f 0) ≠ 0 := by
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
  have hlt : ∀ i j : Fin r, i < j → False := fun i j h => h.ne (Subsingleton.elim i j)
  refine ⟨f, f.2, ?_⟩
  rw [hw, hN.one_flatValue hω hl (fun i j h => (hlt i j h).elim) f.2
    (isFlatBorelFamily_flatBorelFamily pD f) (fun i j h => (hlt i j h).elim), flatBorelFamily_zero]
  intro hz
  apply hψne
  rw [← hfavg, hz]
  funext g
  simp [kpSectionAverage, kpSectionAverageIntegrand]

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

local notation "w₀" => (Fin.revPerm : Equiv.Perm (Fin (m + 1)))
local notation "PowerCenter" => kpPowerCenterPreimage D₀ c
local notation "S₀" => kpRationalPowerCenterSubgroup D₀ c σ
local notation "a₀" => σ (GroupScheme.GeneralLinear.permGL K w₀)
local notation "Hs(" H ")" => kpAdelicLocalProduct D₀ H
private local instance (H : ∀ v, Subgroup ((D₀).localCocycle v).Extension) :
    MeasurableSpace (kpStarQuotient D₀ c σ H) := borel _

set_option maxHeartbeats 2400000 in
include hcoeff in
/-- The selected tensor with nonzero long integral gives a nonzero normalized value
on the inverse image of that tensor under the star isomorphism. -/
theorem smooth_succ (hr : 2 ≤ m + 1) (hε : Function.Injective ε) (hμ : IsCovolumeOneAdeleHaar μ)
    (hfact : KPFactorizableSectionsProperties D₀ c hOpen hπ hA σ hσ ε)
    (hsvn : KPAdelicStoneVonNeumannProperties D₀ c hOpen σ hσ ε)
    {N : Equiv.Perm (Fin (m + 1)) → (G → ℂ) → G → ℂ}
    (hN : IsKPNormalizedIntertwiningFamily D₀ c hOpen hπ hA σ hσ ε μ N)
    {ω : PowerCenter →* ℂˣ} {l : Fin (m + 1) → ℝ} (hω : IsKPEisensteinCharacter D₀ c σ ε ω)
    (hl : IsKPEisensteinExponent D₀ c ω l) (hExc : IsKPAdelicExceptionalCharacter D₀ c ω)
    {η : Fin (m + 1) → Fin (m + 1) → HeckeCharacter K}
    (hη : ∀ i j, i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (η i j))
    {Λ : Fin (m + 1) → Fin (m + 1) → ℂ → ℂ}
    (hΛ : ∀ i j, i < j → (η i j).IsCompletedLFunction (Λ i j)) :
    ∃ f ∈ kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω, N w₀ (flatBorelFamily p f 0) ≠ 0 := by
  let := (D₀).adelic_isTopologicalGroup hOpen
  obtain ⟨H, hH, hC, hT, χ, hχ, S, hS, hLH, ψ, P, hψ, hψ₀, hP, hprod, hlev,
    x₀, xb, S', hxb, hS', hnz⟩ := hasKPExceptionalLongTestTensor hζ c hc ρ hJ s hs hcoeff
      hOpen hπ σ hσ ε μ hμ hsvn hω
  obtain ⟨E, hE, hEne, ⟨B, hcomp⟩, -⟩ :=
    exists_kpExceptionalStarTensorLongComparison hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ
      hr H hH hC hT ε hε ω hω hExc χ hχ hl η hη Λ hΛ S hS hLH ψ P hψ hψ₀ hP hprod hlev μ hμ
  have hla : StrictAnti l := by
    intro i j hij
    have hgap := hExc.natCast_mul_sub_eq hl hij.le
    have hpos : 0 < (j.val : ℝ) - i.val := sub_pos.mpr (by exact_mod_cast hij)
    exact sub_pos.mp (pos_of_mul_pos_right (hgap ▸ hpos) (Nat.cast_nonneg n))
  let Ω := kpExceptionalIntertwiningChamber l
  have hzero : (0 : Fin (m + 1) → ℂ) ∈ Ω := by simpa [Ω, kpExceptionalIntertwiningChamber] using hla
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
  have : CompactSpace (kpStarQuotient D₀ c σ H') :=
    ((hsvn ω₁ hω₁).2 ωr' hωr' H' hH' hC' hT' χ' hχ').1
  let x := (D₀).coverMap x₀
  refine ⟨f, f.2, ne_zero_of_average hN hμ hω hl
    (fun ω' hω' _ _ hj => kpWeil_exists_isKPRootPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff
      hOpen hπ σ hσ ε ω' hω' hj)
    (fun _ _ hj => kpWeil_commutatorElement_coroot_pow_eq_one hζ c hc ρ hJ s hs hcoeff hj)
    hla hη hΛ f.2 hωw H' hH' hC' hT' χ' hχ' μ₁ x (E x) (hE x)
    ((hEne x₀ xb hxb S' hS' 0 hzero).mpr hnz) B ?_⟩
  intro ν hν
  have hdom := hν.1
  have heq := kpNormalizedIntertwining_kpSectionAverage D₀ c hOpen hπ σ hσ hA H
    hfact hω hl hH hC hT χ hχ μ₀ hμ₀ hμ₀inv w₀ (Hs(H')) hHw hT' χ' hχeq
    μ₁ hμ₁ hμ₁inv μ hμ f.2 ν hdom
  rw [hfavg] at heq
  exact ⟨(hcomp ν hν).1, by rw [← heq]; exact (hcomp ν hν).2 x⟩

end Cover
end LongKFinite
end Langlands.KazhdanPatterson
