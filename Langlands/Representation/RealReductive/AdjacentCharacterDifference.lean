import Langlands.Representation.RealReductive.CayleyWallInducedExpansions
import Langlands.Representation.RealReductive.CayleyWallDensity
import Langlands.Representation.RealReductive.ZeroSplitRateTests

/-! # The difference of the Cayley induction and the two adjacent limits -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical ContDiff Manifold Topology
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w i
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {h t : LieSubalgebra ℝ R.lieAlgebra}

/-- A regular class function with polynomially bounded Cartan expansions
and Weyl matching, zero on two specified regular Cartans. -/
def HasTwoCartanVanishing (R : RealReductiveGroup 𝔸 G)
    (t h : LieSubalgebra ℝ R.lieAlgebra) (χ : R.envelopingCenter →ₐ[ℂ] ℂ) (θ : G → ℂ) : Prop :=
  R.HasPolynomialCartanExpansions θ χ ∧ R.HasWeylWallMatching θ ∧
  (∀ a g, R.IsRegular g → θ (a * g * a⁻¹) = θ g) ∧
  R.VanishesOnRegularCartan t θ ∧ R.VanishesOnRegularCartan h θ

variable [ConnectedSpace G]

theorem HasTwoCartanVanishing.eq_zero_of_one_pair {lam : t →ₗ[ℝ] ℂ} {Δ : Set (t →ₗ[ℝ] ℂ)}
    {ht : R.IsCompactCartan t} {hΔ : R.IsPositiveSystem t Δ} {θ : G → ℂ}
    (hv : R.HasTwoCartanVanishing t h (R.compactCartanCentralCharacter ht hΔ lam) θ)
    (hp : HasRealCorootValuesOnePair (R.complexCartanForm lam))
    (hc : ∀ (b : LieSubalgebra ℝ R.lieAlgebra) (hb : R.IsThetaStableCartan b)
      {α : b →ₗ[ℝ] ℂ}, R.IsRealCartanRoot b α → ∀ (P : R.RealCartanRootTriple b α)
      (hf : R.IsCompactCartan (P.inverseCayleyCartan hb.1)) (μ : P.inverseCayleyCartan hb.1 →ₗ[ℝ] ℂ),
      R.cartanSliceParameterCharacter hf.1 (R.cartanSliceForm _ μ) =
        R.compactCartanCentralCharacter ht hΔ lam →
      μ (P.inverseCayleyNormal hb.1) = 0 → ∃ x : G, R.conjSubalgebra x b = h)
    (g : G) (hg : R.IsRegular g) : θ g = 0 := by
  obtain ⟨hx,hm,hi,hv,hv'⟩ := hv
  refine eq_zero_of_one_pair_of_weylMatching ht hΔ hp hx hm hi hv ?_ g hg
  intro b hb α ha P hf μ hχ hz
  obtain ⟨x,he⟩ := hc b hb ha P hf μ hχ hz
  exact hv'.of_conj hi he

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
open private localDensity_one from Langlands.Representation.RealReductive.CayleyAdjacentCharacters

private theorem limit_expansions_matching {lam : t →ₗ[ℝ] ℂ} {Δ : Set (t →ₗ[ℝ] ℂ)}
    {δ : HilbertRepresentation.{v,w} G} {Θ : R.zeroGroup → ℂ}
    (hl : R.IsLimitOfDiscreteSeries t lam Δ δ) (hn : R.IsNondegenerateParameter t lam Δ)
    (hu : δ.IsUnitary) (hΘ : IsRegularCharacterFunction (R := R) δ 1 μ Θ) :
    let θ := Θ ∘ (R.fullSliceEquiv (R.zeroGroup_eq_top_of_isCompactCartan hl.1)).symm
    R.HasPolynomialCartanExpansions θ (R.compactCartanCentralCharacter hl.1 hl.2.2.1 lam) ∧
    R.HasWeylWallMatching θ := by
  let := R.t2Space
  let := R.secondCountableTopology
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan hl.1
  have hs := R.lieSplitComponent_eq_bot_of_isCompactCartan hl.1
  have hirr : δ.IsIrreducible :=
    (isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule (π := δ.toFrechet)
      (R.isAdmissibleLC_of_isLimitOfDiscreteSeries hl)
      (isHarishChandraModuleOf_harishChandra R δ.toFrechet)).mpr
        (connectedNondegenerateLimitIrreducible 𝔸 G R t lam Δ δ hl hn)
  exact ⟨R.hasPolynomialCartanExpansions_of_limit hl hirr (localDensity_one h₀ hΘ),
    hasWeylWallMatching_of_unitary h₀ hs hirr hu hΘ⟩

namespace RealCartanRootTriple
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "N" => P.inverseCayleyNormal (And.left hh)
variable {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}
  {β lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
  (hg : R.compactCartanCorootGenerator β = P.inverseCayleyNormal hh.1)
local notation "Δ₁" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "Δ₂" => ((insert (-β) S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "M" => Q.zeroLeviSubgroup
local notation "U" => P.wallLeviExtension hh ht Q hQ
variable {δ₁ δ₂ : HilbertRepresentation.{v,w} G}

include hg ht in
omit [MeasurableSpace G] [BorelSpace G] in
theorem normal_zero_of_adjacent_limits
    (h₁ : R.IsLimitOfDiscreteSeries k lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries k lam Δ₂ δ₂) :
    lam N = 0 := by
  have ha := h₁.2.2.2.1 β (show β ∈ Δ₁ from Finset.mem_insert_self _ _)
  have hb := h₂.2.2.2.1 (-β) (show -β ∈ Δ₂ from Finset.mem_insert_self _ _)
  rw [R.rootPairing_neg ht.2, neg_nonneg] at hb
  apply Complex.ext (IsHarishChandraParameter.re_eq_zero R ht h₁.2.1 _)
  rw [← hg, ← R.compactCartanCorootEvaluation_eq_im_generator,
    R.compactCartanCorootEvaluation_apply, le_antisymm hb ha, mul_zero, Complex.zero_im]

include hα hg in
set_option maxHeartbeats 2400000 in
/-- The induction and the sum of adjacent unitary limits have matching
singular expansions and agree on the two regular Cartans. -/
theorem hasTwoCartanVanishing_of_adjacent [Fintype (M ⧸ U)]
    {μM : Measure Q.zeroLevi.zeroGroup} [μM.IsHaarMeasure] {δ : HilbertRepresentation.{v,i} M}
    {Θ Θ₁ Θ₂ : R.zeroGroup → ℂ} (hR : R.IsConnectedRealPoints)
    (h₁ : R.IsLimitOfDiscreteSeries k lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries k lam Δ₂ δ₂)
    (hn₁ : R.IsNondegenerateParameter k lam Δ₁) (hn₂ : R.IsNondegenerateParameter k lam Δ₂)
    (hu₁ : δ₁.IsUnitary) (hu₂ : δ₂.IsUnitary)
    (hw : P.IsWallLeviSeries hh ht Q hQ μM S β lam δ)
    (hd : Q.IsBasicData δ 0) (hirr : Q.zeroLevi.IsIrreducibleDiscreteSeries δ)
    (hΘ : IsRegularCharacterFunction (R := R) (Q.normalizedInduction δ 0) 1 μ Θ)
    (hΘ₁ : IsRegularCharacterFunction (R := R) δ₁ 1 μ Θ₁)
    (hΘ₂ : IsRegularCharacterFunction (R := R) δ₂ 1 μ Θ₂)
    (hv : P.HasAdjacentWallValues hh ht Θ Θ₁ Θ₂) :
    let e := (R.fullSliceEquiv (R.zeroGroup_eq_top_of_isCompactCartan ht)).symm
    R.HasTwoCartanVanishing k h (R.compactCartanCentralCharacter ht h₁.2.2.1 lam)
      (Θ ∘ e - Θ₁ ∘ e - Θ₂ ∘ e) := by
  let := R.t2Space
  let := R.secondCountableTopology
  let h₀ := R.zeroGroup_eq_top_of_isCompactCartan ht
  let hs := R.lieSplitComponent_eq_bot_of_isCompactCartan ht
  let e := (R.fullSliceEquiv h₀).symm
  have hz := P.normal_zero_of_adjacent_limits hh ht hg h₁ h₂
  have hx := P.hasPolynomialCartanExpansions_of_wallLeviSeries hh ht Q hQ h₁.2.2.1 hz hR hw hd hirr hΘ
  have hm := (Q.isFiniteTemperedCharacterSum_of_basic hR h₀ hd (fun _ _ => rfl) hΘ).hasWeylWallMatching h₀ hs
  obtain ⟨hx₁,hm₁⟩ := limit_expansions_matching h₁ hn₁ hu₁ hΘ₁
  obtain ⟨hx₂,hm₂⟩ := limit_expansions_matching h₂ hn₂ hu₂ hΘ₂
  rw [R.compactCartanCentralCharacter_eq_of_positiveSystems ht h₂.2.2.1 h₁.2.2.1 lam] at hx₂
  refine ⟨(hx.sub hx₁).sub hx₂,(hm.sub hm₁).sub hm₂,?_,?_,?_⟩
  · intro a g hr
    have hreg := fun g => (R.isRegular_conjugate_iff a g).mpr
    exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (R.fullSliceCharacter_conj h₀ hs hΘ a hreg hr)
      (R.fullSliceCharacter_conj h₀ hs hΘ₁ a hreg hr)) (R.fullSliceCharacter_conj h₀ hs hΘ₂ a hreg hr)
  · intro g hr hf
    have hc : g ∈ R.compactCartanSubgroup k := R.mem_compactCartanSubgroup.mpr
      ⟨by rw [connectedComponentOfOne_eq_top]; trivial, hf⟩
    obtain ⟨h0,h1⟩ := hv.1 (e g) hc hr
    change Θ (e g) - Θ₁ (e g) - Θ₂ (e g) = 0
    rw [sub_sub, h1, h0, sub_zero]
  · intro g hr hf
    let y : R.cartanSubgroup h := ⟨e g,R.mem_cartanSubgroup.mpr hf⟩
    have he := P.eq_add_of_hasAdjacentWallValues hh hα ht hg h₁.2.2.1 h₂.2.2.1 hR hΘ hΘ₁ hΘ₂ hv y hr
    change Θ y - Θ₁ y - Θ₂ y = 0
    rw [sub_sub, he, sub_self]

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
