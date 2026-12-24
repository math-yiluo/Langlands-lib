import Langlands.Endoscopy.Real.ProductRealSignedInduction
import Langlands.Representation.RealReductive.IntermediateSubgroupCharacter
import Langlands.Representation.RealReductive.TemperedCharacterWeightComparisonProof

/-! # Absolute normalization after summing over components -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open MeasureTheory RealReductive RealReductive.RealReductiveGroup Langlands.Archimedean
open scoped Classical RealReductive
attribute [local instance] connectedComponentNormal
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (hc : R.IsConnectedRealPoints)
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
  {δ : HilbertRepresentation.{v,w} G}
  {τ : HilbertRepresentation.{v,w} (Subgroup.connectedComponentOfOne R.zeroGroup)}

local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "H" => Subgroup.connectedComponentOfOne R.zeroGroup
local notation "Q" => R.zeroGroup ⧸ H
local notation "R₀" => R.zeroReductive hI
local notation "S" => RealReductiveGroup.identityComponent R₀
local notation "point" => R.zeroGroupIdentityComponentPoint hI

omit [μ.IsHaarMeasure] in
private theorem localDensity {Φ : (S).zeroGroup → ℂ}
    (hΦ : IsRegularCharacterFunction τ (1 : (S).splitComponent →* ℂˣ)
      ((R.zeroGroupIdentityComponentMeasure μ).comap (S).zeroGroup.subtype) Φ) :
    IsLocalRegularTraceDensity (R := S) τ 1
      ((R.zeroGroupIdentityComponentMeasure μ).comap (S).zeroGroup.subtype) (Φ ∘ point) := by
  refine ⟨hΦ.1.comp (show Continuous (point) from (R.zeroGroupIdentityComponentHomeomorph hI).symm.continuous).continuousOn
    (fun _ hx => hx), ?_⟩
  intro x hx
  refine ⟨⟨(S).regularSet,(S).isOpen_regularSet⟩,hx,Set.Subset.rfl,?_⟩
  intro f _
  have he (g : (S).zeroGroup) : (Φ ∘ point) g = Φ g := congrArg Φ (Subtype.ext rfl)
  simp only [he]
  exact ⟨hΦ.2.1 _ f.property,hΦ.2.2 _ f.property⟩

set_option maxHeartbeats 900000 in
/-- The full induction gives a sum with scalar one for every coset section. -/
theorem InducedTerm.trace [Fintype Q] {Φ : (S).zeroGroup → ℂ}
    (hi : InducedTerm R μ τ δ Θ)
    (hΦ : IsRegularCharacterFunction τ (1 : (S).splitComponent →* ℂˣ)
      ((R.zeroGroupIdentityComponentMeasure μ).comap (S).zeroGroup.subtype) Φ)
    (r : Q → R.zeroGroup) (hr : ∀ q, QuotientGroup.mk (r q) = q)
    (x : H) (hx : R.IsRegular ((x : R.zeroGroup) : G)) :
    Θ (x : R.zeroGroup) = normalSubgroupCharacterSum H r (Φ ∘ point) x := by
  let e := (R₀).fullSliceEquiv (R.zeroGroup_zeroReductive hI)
  let μ₀ : Measure (R₀).zeroGroup := μ.map e.symm
  have hμ₀ : μ₀.IsHaarMeasure := e.symm.isHaarMeasure_map μ
  have hmap : μ₀.map (Subtype.val : (R₀).zeroGroup → R.zeroGroup) = μ := by
    change (μ.map e.symm).map e = μ
    have he : Measurable (e : (R₀).zeroGroup → R.zeroGroup) := e.continuous.measurable
    have he' : Measurable (e.symm : R.zeroGroup → (R₀).zeroGroup) := e.symm.continuous.measurable
    rw [Measure.map_map he he', show e ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]
  have htest := R.isRegularCharacterFunction_restrict_zeroGroup hI hmap
    (χ := 1) (by simp only [MonoidHom.one_apply, Units.val_one]; exact continuous_const)
    hi.term.character
  have hlocal : IsLocalRegularTraceDensity (R := S) τ 1
      ((R₀).componentSliceMeasure (R.zeroGroup_zeroReductive hI) μ₀) (Φ ∘ point) := by
    change IsLocalRegularTraceDensity (R := S) τ 1
      (((μ₀.map (Subtype.val : (R₀).zeroGroup → R.zeroGroup)).comap (Subgroup.subtype H)).comap
        (S).zeroGroup.subtype) (Φ ∘ point)
    rw [hmap]
    exact localDensity hc hΦ
  obtain ⟨L,hL⟩ := hi.model
  exact (R₀).fullSliceCharacter_eq_intermediateSubgroupCharacterSum
    (R.zeroGroup_zeroReductive hI) (R.zeroReductive_lieSplitComponent hI) htest
    H (le_refl H) τ τ.action (fun _ => rfl) L hL (Φ ∘ point) hlocal r hr x
    ((R.isRegular_zeroReductive_iff hI _).mpr hx)

variable {h : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (h →ₗ[ℝ] ℂ)}
  (hell : R.IsEllipticCartan h) (hP : R.IsCartanPositiveSystem h P)
  [PreconnectedSpace (R.cartanSubgroup h)]

local notation "B" => R.cartanSubgroup h
local notation "N" => Subgroup.normalizer (B : Set R.zeroGroup)
local notation "W" => R.cartanWeylGroup h
local notation "J" => cartanIdentityComponentWeylSubgroup R h
local notation "comp" => R.cartanNormalizerComponentMap h

/-- A component contributing to the identity Weyl coset is the identity component. -/
theorem componentToWeyl_ker : (cartanComponentToWeylQuotient hell hI).ker = ⊥ := by
  apply eq_bot_iff.mpr
  intro q hq
  obtain ⟨n,rfl⟩ := R.surjective_cartanNormalizerComponentMap hI hell q
  rw [MonoidHom.mem_ker, cartanComponentToWeylQuotient_apply, QuotientGroup.eq_one_iff] at hq
  obtain ⟨m,hm,he⟩ := hq
  have hd : m⁻¹ * n ∈ (B).subgroupOf N := QuotientGroup.eq.mp he
  have hmn : comp m = comp n := QuotientGroup.eq.mpr (cartan_le_component (h := h) hd)
  exact Subgroup.mem_bot.mpr (hmn.symm.trans hm)

local notation "Btilde" => R.rhoCover h P
local notation "Btilde₀" => R.rhoCoverOnIdentityComponent h P
local notation "proj" => R.rhoCoverProjection h P
local notation "reg" => R.rhoCoverRegularSet h P
local notation "den" => R.weylDenominator h P
local notation "weylMap" => rhoCoverWeylMap hc (And.left hell) hP
local notation "ε" => cartanWeylSignature hc (And.left hell) (P := P)

/-- The numerator on the entire regular cover with sign determined by the differential. -/
def SignedNumerator (Θ : R.zeroGroup → ℂ) (η : Btilde →* ℂˣ) (lam : h →ₗ[ℝ] ℂ) : Prop :=
  ∀ x ∈ reg, den x * Θ (proj x) =
    parameterSign hc P lam * rhoCoverWeylAlternant hc hell.1 hP η x

set_option maxHeartbeats 950000 in
theorem InducedTerm.signed [Fintype Q] {Φ : (S).zeroGroup → ℂ} {η : Btilde →* ℂˣ}
    {lam : h →ₗ[ℝ] ℂ} (hi : InducedTerm R μ τ δ Θ)
    (hs : SignedComponentSeries hc hell hP μ η lam τ Φ) : SignedNumerator hc hell hP Θ η lam := by
  let r := cartanNormalizerComponentRepresentative hI hell
  have hr := cartanNormalizerComponentMap_representative hI hell
  let Φ₀ (g : R.zeroGroup) : ℂ := if hg : g ∈ H then Φ (point ⟨g, hg⟩) else 0
  have hΦ₀ (y : H) : Φ₀ (y : R.zeroGroup) = Φ (point y) := dite_eq_left y.2
  have hΦloc (x : Btilde) (hx : x ∈ Btilde₀) (hxreg : x ∈ reg) :
      den x * Φ₀ (proj x) = parameterSign hc P lam * ∑ᶠ j : J, ε j * (η (weylMap j x) : ℂ) :=
    (congrArg (den x * ·) (hΦ₀ ⟨proj x, hx⟩)).trans (hs.numerator ⟨x,hx⟩ hxreg)
  have hΘloc (x : Btilde) (hx : x ∈ Btilde₀) (hxreg : x ∈ reg) :
      Θ (proj x) = (1 : ℂ) * ∑ᶠ q : Q, Φ₀ (proj (weylMap (r q : W) x)) := by
    let xH : H := ⟨proj x, hx⟩
    have hxG : R.IsRegular ((xH : R.zeroGroup) : G) :=
      R.isRegular_of_mem_rhoCoverRegularSet hc hell.1 hP
        (fun _ hα => R.finrank_cartanRootSpace_eq_one hell.1 hα) hxreg
    refine (hi.trace hc hs.character (fun q => (r q : R.zeroGroup)) hr xH hxG).trans ?_
    rw [one_mul, normalSubgroupCharacterSum]
    congr 1
    funext q
    have hproj : ((normalSubgroupConjugation H (r q : R.zeroGroup)).symm xH :
        R.zeroGroup) = (proj (weylMap (r q : W) x) : R.zeroGroup) := by
      rw [normalSubgroupConjugation_symm_coe, rhoCoverWeylMap_mk]
      change (r q : R.zeroGroup)⁻¹ * (proj x : R.zeroGroup) * (r q : R.zeroGroup) =
        ((rhoCoverWeylHom hI hell.1 hP (r q) x).1.1 : R.zeroGroup)
      rw [coe_rhoCoverWeylHom, weylConjHom_apply, coe_cartanConj]
      rfl
    rw [← hproj, hΦ₀]
    rfl
  intro x hx
  have hmem : x ∈ Btilde₀ := cartan_le_component (h := h) (proj x).property
  have he := weylAlternant_of_component_sum hell hc hP r hr hΦloc hΘloc x hmem hx
  rw [componentToWeyl_ker hc hell, Nat.card_unique] at he
  simpa using he

/-- Realization with the absolute coefficient for a regular genuine differential. -/
theorem exists_signedNumerator (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    {η : Btilde →* ℂˣ} (hη : R.IsGenuineRhoCoverCharacter h P η)
    (hN : ¬ R.HasNegativeRhoCoverWeylStabilizer h P η)
    {lam : h →ₗ[ℝ] ℂ} (hLam : R.IsRhoCoverDifferential h P η lam)
    (hReg : R.IsRegularParameter h lam) :
    ∃ (δ : HilbertRepresentation.{v,w} G) (Θ : R.zeroGroup → ℂ),
      DiscreteTerm R μ δ Θ ∧ SignedNumerator hc hell hP Θ η lam := by
  let : Finite Q := (compactCartanIdentityComponent (R₀)).2.2.1
  let : Fintype Q := Fintype.ofFinite _
  obtain ⟨_, τ, Φ, hs⟩ := exists_signedComponentSeries.{u,v,w} hc hell hP μ hη hN hLam hReg
  obtain ⟨δ, Θ, hi⟩ := hs.induce hη.1 hN
  exact ⟨δ, Θ, hi.term, hi.signed hc hell hP hs⟩

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
