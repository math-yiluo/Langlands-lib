import Langlands.Representation.RealReductive.CartanOccurrenceCentralCharacter
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterReductionProof
import Langlands.Representation.RealReductive.FiniteIndexHilbertConstituent
import Langlands.Representation.RealReductive.ZeroGroupCharacterAverage
import Langlands.Representation.RealReductive.ZeroGroupRestriction

/-! # Inducing a prescribed elliptic Cartan coefficient -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean MeasureTheory

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)}

attribute [local instance] connectedComponentNormal

local notation "B" => R.cartanSubgroup 𝔥
local notation "H" => Subgroup.connectedComponentOfOne R.zeroGroup
local notation "Q" => R.zeroGroup ⧸ H
local notation "J" => cartanIdentityComponentWeylSubgroup R 𝔥
local notation "W" => R.cartanWeylGroup 𝔥
local notation "ZB" => R.cartanCentralSubgroup 𝔥
local notation "Btilde" => R.rhoCover 𝔥 P
local notation "Btilde₀" => R.rhoCoverOnIdentityComponent 𝔥 P
local notation "proj" => R.rhoCoverProjection 𝔥 P
local notation "reg" => R.rhoCoverRegularSet 𝔥 P
local notation "den" => R.weylDenominator 𝔥 P

variable (hc : R.IsConnectedRealPoints) (hell : R.IsEllipticCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P)

local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "S" => RealReductiveGroup.identityComponent (R.zeroReductive hI)
local notation "i" =>
  ContinuousMulEquiv.symm (RealReductiveGroup.fullSliceEquiv S
    (R.zeroGroup_identityComponent_zeroReductive hI))
local notation "weylMap" => rhoCoverWeylMap hc (And.left hell) hP
local notation "ε" => cartanWeylSignature hc (And.left hell) (P := P)

/-- On the regular cover above the identity component, the Weyl numerator
is a nonzero scalar multiple of the identity-component alternant of the seed. -/
def HasPrescribedIdentityComponentCartanNumerator
    (Φ : (S).zeroGroup → ℂ) (η : Btilde →* ℂˣ) : Prop :=
  ∃ d : ℂ, d ≠ 0 ∧ ∀ (x : Btilde) (hx : x ∈ Btilde₀), x ∈ reg →
    den x * Φ (i ⟨proj x, hx⟩) = d * ∑ᶠ j : J, ε j * (η (weylMap j x) : ℂ)

open Classical in
set_option maxHeartbeats 650000 in
/-- Inducing an irreducible unitary representation with a prescribed local
Cartan numerator yields a Hilbert constituent with the prescribed coefficient. -/
theorem exists_induced_ellipticCartanCoefficient
    (hHC : HarishChandraRegularCharacterStatement.{u, u, v, w})
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {τ : HilbertRepresentation.{v, w} H}
    (hU : τ.IsUnitary) (hIrr : τ.IsIrreducible)
    {Φ : (S).zeroGroup → ℂ}
    (hΦ : IsRegularCharacterFunction τ (1 : (S).splitComponent →* ℂˣ)
      ((R.zeroGroupIdentityComponentMeasure μ).comap (S).zeroGroup.subtype) Φ)
    {η : Btilde →* ℂˣ} (hη : Continuous η) (hN : ¬ R.HasNegativeRhoCoverWeylStabilizer 𝔥 P η)
    (hnum : HasPrescribedIdentityComponentCartanNumerator hc hell hP Φ η) :
    letI : Finite Q := (compactCartanIdentityComponent (R.zeroReductive hI)).2.2.1
    letI : Fintype Q := Fintype.ofFinite Q
    ∃ (δ : HilbertRepresentation.{v, w} G) (L : δ.Space →ₗᵢ[ℂ] PiLp 2 (fun _ : Q => τ.Space)),
      IsClosed (L.toLinearMap.range : Set (PiLp 2 (fun _ : Q => τ.Space))) ∧
      (∀ (g : R.zeroGroup) x, L (δ.action (g : G) x) = finiteIndexInducedAction H τ.action g (L x)) ∧
      (δ.restrict R.zeroGroup).IsUnitary ∧ (δ.restrict R.zeroGroup).IsIrreducible ∧
      (∀ (a : R.splitComponent) (x : δ.Space), δ.action (a : G) x = x) ∧
      ∃ Θ : R.zeroGroup → ℂ, IsRegularCharacterFunction δ (1 : R.splitComponent →* ℂˣ) μ Θ ∧
        ∃ c : ℂ, c ≠ 0 ∧ R.IsRhoCoverCoefficient 𝔥 P Θ η c := by
  obtain ⟨d, hd, hnum⟩ := hnum
  let R₀ := R.zeroReductive hI
  let S₀ := R₀.identityComponent
  let i₀ := (S₀.fullSliceEquiv (R.zeroGroup_identityComponent_zeroReductive hI)).symm
  let : Finite Q := (compactCartanIdentityComponent R₀).2.2.1
  let : Fintype Q := Fintype.ofFinite Q
  let Z := (ZB).map (B).subtype
  let eZ : ZB ≃* Z := (ZB).equivMapOfInjective (B).subtype Subtype.val_injective
  have heZ (z : ZB) : (eZ z : R.zeroGroup) = (z.1 : R.zeroGroup) := rfl
  have hZ : Z ≤ Subgroup.center R.zeroGroup := by
    rintro g ⟨z, hz, rfl⟩
    exact hz
  let ωZ : Z →* ℂˣ := (rhoCoverCentralCharacter hc η).comp eZ.symm.toMonoidHom
  have hωZ (z : ZB) : ωZ (eZ z) = rhoCoverCentralCharacter hc η z := by
    change rhoCoverCentralCharacter hc η (eZ.symm (eZ z)) = _
    rw [eZ.symm_apply_apply]
  have hω (z : Z) (hz : (z : R.zeroGroup) ∈ H) (x : τ.Space) :
      τ.action ⟨z, hz⟩ x = (ωZ z : ℂ) • x := by
    obtain ⟨z, rfl⟩ := eZ.surjective z
    rw [hωZ]
    exact action_centralCartan_of_identityComponentCartanFormula hc hell hP μ
      hU hIrr hΦ hη hN hd hnum z hz x
  obtain ⟨σ, L, hClosed, hL, hσU, hσIrr, hσz⟩ :=
    τ.exists_finiteIndexHilbertConstituent_of_centralCharacter H
      R₀.isOpen_connectedComponentOfOne hU hIrr hZ ωZ hω
  let : Nontrivial σ.Space := hσIrr.1
  obtain ⟨C, hCne, hCClosed, hC, e, he⟩ :=
    τ.exists_originalConstituent_of_finiteIndexInducedEmbedding H hU hIrr L hClosed hL
  let χ : R.splitComponent →* ℂˣ := 1
  have hχ : Continuous χ := continuous_one
  let δ := R.extendRepresentation hI χ (Units.continuous_val.comp hχ) σ
  have hδact : (δ.restrict R.zeroGroup).action = σ.action := by
    ext g x
    change (χ (R.splitProjection hI (g : G)) : ℂ)⁻¹ • σ.action (R.zeroProjection hI g) x =
      σ.action g x
    rw [R.splitProjection_zeroGroup, R.zeroProjection_zeroGroup, map_one, Units.val_one, inv_one,
      one_smul]
  have hδU : (δ.restrict R.zeroGroup).IsUnitary := by
    unfold HilbertRepresentation.IsUnitary
    rw [hδact]
    exact hσU
  have hδIrr : (δ.restrict R.zeroGroup).IsIrreducible := by
    unfold HilbertRepresentation.IsIrreducible
    rw [hδact]
    exact hσIrr
  have hδsplit (a : R.splitComponent) (x : δ.Space) : δ.action (a : G) x = x := by
    rw [R.extendRepresentation_action_splitComponent]
    simp [χ]
  have hδL (g : R.zeroGroup) (x : δ.Space) :
      L (δ.action (g : G) x) = finiteIndexInducedAction H τ.action g (L x) := by
    change L ((δ.restrict R.zeroGroup).action g x) = _
    rw [hδact]
    exact hL g x
  obtain ⟨Θ, hΘ, hΘz⟩ := exists_regularCharacter_of_isIrreducible_isUnitary_restrict
    hHC hI μ inferInstance δ χ hδIrr hδU
  have hCδ (g : R.zeroGroup) (hg : g ∈ H) (x : δ.Space) (hx : x ∈ C) :
      (δ.restrict R.zeroGroup).action g x ∈ C := by
    rw [hδact]
    exact hC g hg x hx
  have heδ (h : H) (x : C) :
      e ⟨(δ.restrict R.zeroGroup).action (h : R.zeroGroup) (x : σ.Space),
        hCδ h h.property (x : σ.Space) x.property⟩ = τ.action h (e x) := by
    refine (congrArg e (Subtype.ext ?_)).trans (he h x)
    exact congrArg (fun f => f (h : R.zeroGroup) (x : σ.Space)) hδact
  obtain ⟨c, hcRe, hsum⟩ := R.exists_identityComponent_sum_character_eq_smul
    hI μ hδIrr hδU (Units.continuous_val.comp hχ) hΘ hΦ C hCClosed hCne hCδ e heδ
  have hcNe : c ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hcRe
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) hcRe
  let r := cartanNormalizerComponentRepresentative hI hell
  have hr := cartanNormalizerComponentMap_representative hI hell
  let Φ₀ (g : R.zeroGroup) : ℂ := if hg : g ∈ H then Φ (i₀ ⟨g, hg⟩) else 0
  have hΦ₀ (y : H) : Φ₀ (y : R.zeroGroup) = Φ (i₀ y) := dite_eq_left y.2
  have hΦloc (x : Btilde) (hx : x ∈ Btilde₀) (hxreg : x ∈ reg) :
      den x * Φ₀ (proj x) = d * ∑ᶠ j : J, ε j * (η (weylMap j x) : ℂ) :=
    (congrArg (den x * ·) (hΦ₀ ⟨proj x, hx⟩)).trans (hnum x hx hxreg)
  have hΘloc (x : Btilde) (hx : x ∈ Btilde₀) (hxreg : x ∈ reg) :
      Θ (proj x) = c⁻¹ * ∑ᶠ q : Q, Φ₀ (proj (weylMap (r q : W) x)) := by
    let xH : H := ⟨proj x, hx⟩
    have hxG : R.IsRegular ((xH : R.zeroGroup) : G) :=
      R.isRegular_of_mem_rhoCoverRegularSet hc hell.1 hP
        (fun _ hα => R.finrank_cartanRootSpace_eq_one hell.1 hα) hxreg
    have hmean := hsum (fun q => (r q : R.zeroGroup)) hr xH hxG
    have hproj (q : Q) : ((normalSubgroupConjugation H (r q : R.zeroGroup)).symm xH :
        R.zeroGroup) = (proj (weylMap (r q : W) x) : R.zeroGroup) := by
      rw [normalSubgroupConjugation_symm_coe, rhoCoverWeylMap_mk]
      change (r q : R.zeroGroup)⁻¹ * (proj x : R.zeroGroup) * (r q : R.zeroGroup) =
        ((rhoCoverWeylHom hI hell.1 hP (r q) x).1.1 : R.zeroGroup)
      rw [coe_rhoCoverWeylHom, weylConjHom_apply, coe_cartanConj]
      rfl
    have hsumEq : (∑ᶠ q : Q, Φ₀ (proj (weylMap (r q : W) x))) = c * Θ (proj x) := by
      rw [← hmean]
      congr 1
      funext q
      rw [← hproj q, hΦ₀]
    rw [hsumEq, ← mul_assoc, inv_mul_cancel₀ hcNe, one_mul]
  have hΘcentral (z : ZB) (x : Btilde) (_ : x ∈ reg) :
      Θ ((z.1 : R.zeroGroup) * (proj x : R.zeroGroup)) =
        (η (rhoCoverCentralLift hI P z) : ℂ) * Θ (proj x) := by
    refine hΘz ⟨z.1, z.2⟩ _ (fun y => ?_) _
    change (δ.restrict R.zeroGroup).action (z.1 : R.zeroGroup) y = _
    rw [hδact]
    change (σ.action (z.1 : R.zeroGroup)) y = (rhoCoverCentralCharacter hc η z : ℂ) • y
    have hzy := hσz (eZ z) (show σ.Space from y)
    rw [heZ, hωZ] at hzy
    exact hzy
  obtain ⟨b, hb, hcoeff⟩ := exists_rhoCoverCoefficient_of_component_character_average
    hc hell hP hη hN r hr (mul_ne_zero (inv_ne_zero hcNe) hd) hΦloc hΘloc hΘcentral
  exact ⟨δ, L, hClosed, hδL, hδU, hδIrr, hδsplit, Θ, hΘ, b, hb, hcoeff⟩

end Langlands.RealReductive.RealReductiveGroup
