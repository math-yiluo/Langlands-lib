import Langlands.Covering.KazhdanPatterson.KPSectionTameFactors
import Langlands.Covering.KazhdanPatterson.LocalPowerIndex

/-! # Restricting auxiliary factors on the powered orbit -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

namespace Langlands.KazhdanPatterson
open Global GlobalClassFieldTheory.Reciprocity KTheory IsDedekindDomain
open TraceFormula GeneralLinear BaseChange QuotientIntegration _root_.MeasureTheory
open NumberField hiding FinitePlace InfinitePlace
open NormalizedTwoCocycle.Extension (inl projection projection_inl sectionMap)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

section General
variable {Y : Type*} [Group Y] [TopologicalSpace Y]

/-- A clopen restriction imposed on the conjugacy class after taking the power. -/
structure KPSectionCut (Y : Type*) [Group Y] [TopologicalSpace Y] where
  carrier : Set Y
  clopen : IsClopen carrier
  invariant : ∀ x g : Y, g⁻¹ * x * g ∈ carrier ↔ x ∈ carrier

namespace KPSectionCut
variable (S : KPSectionCut Y)

/-- The linear restriction is pulled back along the power map. -/
def linear (n : ℕ) (f : Y → ℂ) : Y → ℂ := ((fun x : Y => x ^ n) ⁻¹' S.carrier).indicator f

/-- The covering restriction is pulled back along the projection. -/
def cover {A : Type*} [CommGroup A] (τ : CentralTwoCocycle Y A) (u : τ.Extension → ℂ) :
    τ.Extension → ℂ := ((projection τ) ⁻¹' S.carrier).indicator u

theorem linear_ne {n : ℕ} {f : Y → ℂ} {x : Y} (h : S.linear n f x ≠ 0) :
    x ^ n ∈ S.carrier ∧ f x ≠ 0 := by
  have hx : x ∈ (fun y : Y => y ^ n) ⁻¹' S.carrier := by_contra fun he => h (Set.indicator_of_notMem he _)
  exact ⟨hx, (Set.indicator_of_mem hx _ : S.linear n f x = f x) ▸ h⟩

theorem cover_ne {A : Type*} [CommGroup A] {τ : CentralTwoCocycle Y A}
    {u : τ.Extension → ℂ} {x : τ.Extension} (h : S.cover τ u x ≠ 0) :
    x.right ∈ S.carrier ∧ u x ≠ 0 := by
  have hx : x ∈ projection τ ⁻¹' S.carrier := by_contra fun he => h (Set.indicator_of_notMem he _)
  exact ⟨hx, (Set.indicator_of_mem hx _ : S.cover τ u x = u x) ▸ h⟩

theorem linear_conj (n : ℕ) (f : Y → ℂ) (x g : Y) :
    S.linear n f (g⁻¹ * x * g) = if x ^ n ∈ S.carrier then f (g⁻¹ * x * g) else 0 := by
  have he : (g⁻¹ * x * g) ^ n = g⁻¹ * x ^ n * g := by
    simpa only [inv_inv] using conj_pow (a := g⁻¹) (b := x) (i := n)
  simp only [linear, Set.indicator, Set.mem_preimage, he, S.invariant]

theorem detects {n : ℕ} {f : Y → ℂ} {x : Y} (h : KPSectionDetectsAt x f)
    (hx : x ^ n ∈ S.carrier) : KPSectionDetectsAt x (S.linear n f) := by
  have he : S.linear n f x = f x := by apply Set.indicator_of_mem; exact hx
  refine ⟨ne_of_eq_of_ne he h.1, fun g => ?_⟩
  rw [he, S.linear_conj, ite_eq_left hx]
  exact h.2 g

private theorem indicator_test {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {g : Z → Y} (hg : Continuous g) {u : Z → ℂ} (hu : IsLocallyConstant u)
    (hk : HasCompactSupport u) : IsLocallyConstant ((g ⁻¹' S.carrier).indicator u) ∧
      HasCompactSupport ((g ⁻¹' S.carrier).indicator u) := by
  refine ⟨((⟨u, hu⟩ : LocallyConstant Z ℂ).indicator (S.clopen.preimage hg)).isLocallyConstant, ?_⟩
  apply HasCompactSupport.of_support_subset_isCompact hk.isCompact
  intro z hz
  apply subset_tsupport u
  intro h
  exact hz (Set.indicator_apply_eq_zero.mpr (fun _ => h))

end KPSectionCut
end General

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : Global.FinitePlace K)
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "w" => (Sum.inl v : KTheory.NumberFieldPlace K)
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "τ" => C.datum.localCocycle (.inl v)
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "κ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "H" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "star" => kpTwistedStarMap (kpFinitePlace_natCast_ne_zero v) κ H c

private theorem cover_conj (S : KPSectionCut G) (u : (τ).Extension → ℂ) (x : G) (g : (σ).Extension) :
    (S.cover τ u ∘ (j).symm) (g⁻¹ * star x * g) =
      if x ^ n ∈ S.carrier then (u ∘ (j).symm) (g⁻¹ * star x * g) else 0 := by
  have he (z : (σ).Extension) : projection τ ((j).symm z) = projection σ z := by
    obtain ⟨a,rfl⟩ := (j).surjective z
    rw [MulEquiv.symm_apply_apply]
    exact (WeilHilbertSymbol.kpTraceTwistedEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs v a).symm
  have hs : projection σ (star x) = x ^ n :=
    projection_kpTwistedStarMap (kpFinitePlace_natCast_ne_zero v) κ H c x
  have hp : projection τ ((j).symm (g⁻¹ * star x * g)) ∈ S.carrier ↔ x ^ n ∈ S.carrier := by
    rw [he, map_mul, map_mul, map_inv, hs, S.invariant]
  split_ifs with hx
  · exact Set.indicator_of_mem (show (j).symm (g⁻¹ * star x * g) ∈ projection τ ⁻¹' S.carrier from hp.mpr hx) _
  · exact Set.indicator_of_notMem (show (j).symm (g⁻¹ * star x * g) ∉ projection τ ⁻¹' S.carrier from mt hp.mp hx) _

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem cut_match (S : KPSectionCut G) {f : G → ℂ} {u : (τ).Extension → ℂ}
    (hm : kpTraceFiniteMatch C v f u) :
    kpTraceFiniteMatch C v (S.linear n f) (S.cover τ u) := by
  intro x hx ν hν hi
  have hl : orbitalIntegral x ν (S.linear n f) =
      if x ^ n ∈ S.carrier then orbitalIntegral x ν f else 0 := by
    split
    · apply integral_congr_ae
      filter_upwards with q
      induction q using Quotient.inductionOn with
      | h g => exact (S.linear_conj n f x g).trans (ite_eq_left (by assumption))
    · refine (integral_congr_ae ?_).trans (integral_zero _ ℂ)
      filter_upwards with q
      induction q using Quotient.inductionOn with
      | h g => exact (S.linear_conj n f x g).trans (ite_eq_right (by assumption))
  have hu : coverOrbitalIntegral σ x (star x) ν (S.cover τ u ∘ (j).symm) =
      if x ^ n ∈ S.carrier then coverOrbitalIntegral σ x (star x) ν (u ∘ (j).symm) else 0 := by
    split_ifs with hx
    · apply integral_congr_ae
      filter_upwards with q
      rw [cover_conj C v S u x, ite_eq_left hx]
    · refine (integral_congr_ae ?_).trans (integral_zero _ ℂ)
      filter_upwards with q
      rw [cover_conj C v S u x, ite_eq_right hx]
  rw [hu, hl]
  split
  · exact hm x hx ν hν hi
  · rw [mul_zero, mul_zero]

set_option maxHeartbeats 900000 in
/-- Matching and the local test conditions survive the same cut on both powered orbits. -/
theorem KPSectionFinitePair.cut (S : KPSectionCut G) {f : G → ℂ} {u : (τ).Extension → ℂ}
    (h : KPSectionFinitePair C v f u) :
    KPSectionFinitePair C v (S.linear n f) (S.cover τ u) := by
  let := C.topology
  let := C.group
  have := (C.tensorTopology (Nat.succ_ne_zero r)).2.2.2.1 w
  have := (kpTrace_place_topology K (r+1) w).1
  obtain ⟨hl,hlk⟩ := S.indicator_test (continuous_id.pow n) h.linear h.test.2.1
  obtain ⟨hu,huk⟩ := S.indicator_test (C.proj w).continuous h.cover h.test.2.2.2.1
  refine ⟨⟨hl.continuous, hlk, hu.continuous, huk, ?_⟩, hl, hu, ?_, cut_match C v S h.matches_star⟩
  · intro a z
    simp only [KPSectionCut.cover, Set.indicator, Set.mem_preimage, map_mul, projection_inl,
      one_mul, h.test.2.2.2.2]
    split <;> simp
  · intro a ha g
    have he : (scalar a * g) ^ n = g ^ n := by
      rw [(show Commute (scalar a) g from Matrix.GeneralLinearGroup.scalar_commute a g).mul_pow, ← map_pow, ha, map_one, one_mul]
    simp only [KPSectionCut.linear, Set.indicator, Set.mem_preimage, he, h.scalar_invariant a ha]

variable (n r) in
/-- The clopen determinant restriction used at power detecting places. -/
def kpSectionDeterminantCut : KPSectionCut G where
  carrier := {g | ∃ b : (F)ˣ, b ^ n = determinant g}
  clopen := (determinantPowerOpenSubgroup n (kpFinitePlace_natCast_ne_zero v) (r+1)).isClopen
  invariant := by
    intro x g
    have he : determinant (g⁻¹ * x * g) = determinant x := by
      rw [map_mul, map_mul, map_inv, mul_comm _ (determinant x), mul_assoc, inv_mul_cancel, mul_one]
    simp only [Set.mem_ofPred_eq, he]

theorem kpSectionDeterminantCut_linear (f : G → ℂ) :
    (kpSectionDeterminantCut n r v).linear n f = f := by
  funext x
  apply Set.indicator_of_mem
  exact ⟨determinant x, (map_pow determinant x n).symm⟩

end Langlands.KazhdanPatterson
