import Langlands.Endoscopy.Tempered.CriticalWeilStatement
import Langlands.Endoscopy.Tempered.CriticalCoordinatesProof
import Langlands.Global.WeilLocalFactorsProof
import Langlands.Global.CanonicalWeilIsometryProof
import Langlands.Global.GeneralLinearLocalInclusionComparison
import Langlands.Global.FiniteAdelicGL.StandardIntegralCompact
import Langlands.Stabilization.Spectral.OutsideLevels
import Langlands.Stabilization.Ordinary.Spectral.LevelCoverage

/-! # Spherical levels on the linear Weil restriction -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 3500000
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicWeilRestriction
open Langlands.Automorphic.DiscreteHeckeIsolation Langlands.Unramified
open Langlands.Stabilization.Spectral Langlands.Stabilization.Ordinary.Spectral
open Langlands.TraceFormula.Ordinary Langlands.TraceFormula

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.Global HeckeSpectrum

universe α β
attribute [local instance] discreteHeckeGeneralLinearIsAffine
  discreteHeckeGeneralLinearLocallyOfFiniteType

namespace WeilLevels
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  {W : GroupScheme (Spec (CommRingCat.of F))} [IsAffine W.X.left]

private theorem near (L : AdelicLevels F W) {U : Set (AdelicGroupPoints F W)}
    (hu : IsOpen U) (h1 : 1 ∈ U) :
    ∀ᶠ p in cofinite, ∀ k ∈ L.L p, ofPlace F W (.inr p) k ∈ U := by
  have hc := AdelicLevels.compact_finiteProduct L.L L.compact (L.away ∅) (L.away_eq ∅)
  obtain ⟨V, hV⟩ := (eventually_away_mem hc hu h1).exists
  have hev : ∀ᶠ p : FinitePlace F in cofinite, (Sum.inr p : Place F) ∉ V :=
    Sum.inr_injective.tendsto_cofinite.eventually V.finite_toSet.compl_mem_cofinite
  filter_upwards [hev] with p hp k hk
  apply hV
  · constructor
    · apply (InfiniteAdelicGroupPoints.completions F W).injective
      rw [map_one]
      funext v
      rw [InfiniteAdelicGroupPoints.completions_apply, ← atInfinitePlace_eq_atPlace_infinite]
      exact atPlace_ofPlace_of_ne F W (.inr p) (.inl v) (by simp) _
    · intro v
      by_cases hv : v = p
      · subst v
        rwa [atPlace_ofPlace_same]
      · rw [atPlace_ofPlace_of_ne F W _ _ (fun h => hv (Sum.inr.inj h))]
        exact (L.L v).one_mem
  · exact (mem_awaySubgroup F W V).mpr fun v hv =>
      atPlace_ofPlace_of_ne F W (.inr p) v (fun h => hp (h ▸ hv)) k

omit [NumberField F] in
private theorem above {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left]
    {C U : Set (AdelicGroupPoints K G)} (hc : IsCompact C) (hu : IsOpen U) (h1 : 1 ∈ U) :
    ∀ᶠ p : FinitePlace F in cofinite, ∀ (w : FinitePlacesAbove K p) g,
      ofPlace K G (.inr w.val) g ∈ C → ofPlace K G (.inr w.val) g ∈ U := by
  obtain ⟨V, hV⟩ := (eventually_away_mem hc hu h1).exists
  have hev : ∀ᶠ p : FinitePlace F in cofinite,
      (Sum.inr p : Place F) ∉ V.image (restrictPlace F K) :=
    Sum.inr_injective.tendsto_cofinite.eventually (V.image (restrictPlace F K)).finite_toSet.compl_mem_cofinite
  filter_upwards [hev] with p hp w g hg
  apply hV _ hg
  refine (mem_awaySubgroup K G V).mpr fun v hv => atPlace_ofPlace_of_ne _ _ _ _ ?_ _
  rintro rfl
  exact hp (Finset.mem_image.mpr ⟨_, hv, congrArg Sum.inr (finitePlacesAbove_under p w)⟩)

variable (n : ℕ)
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)
local notation "M" => GeneralLinearGroupPoints.adelicHomeomorph K n
local notation "R₀" => AdelicGL.finite K n
local notation "S" => FiniteAdelicGL.standardIntegral K n
private abbrev coord (w : FinitePlace K) :
    PlaceGroupPoints K G (.inr w) ≃* FiniteLocalGL K n w :=
  GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of K)
    (placeCompletion K (.inr w))

private theorem matrices (w : FinitePlace K) (g : AdelicGroupPoints K G) :
    FiniteAdelicGL.localProjection K n w (R₀ (M g)) = coord n w (atPlace K G (.inr w) g) := by
  have hz := (GroupScheme.GeneralLinear.affinePointsEquiv_naturality
    (n := Fin n) (R := CommRingCat.of K) (CommAlgCat.ofHom (adeleProjection K (.inr w))) g).symm
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact congrArg (fun z : FiniteLocalGL K n w => z.val i j) hz

variable (e : W ≅ AffineWeil.groupScheme F K
    (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K))) (L : AdelicLevels F W)
local notation "E" => ambientEquiv F K e

private theorem projected :
    ∀ᶠ p in cofinite, ∀ (w : FinitePlacesAbove K p) k, k ∈ L.L p →
      coord n w.val (localProjection F K e (.inr p) (.inr w.val) k) ∈
        FiniteAdelicGL.localIntegral K n w.val := by
  let U := {x : AdelicGroupPoints F W | R₀ (M (E x)) ∈ S}
  have ho : IsOpen U :=
    (S).isOpen.preimage ((R₀).continuous.comp ((M).continuous.comp (E).continuous))
  have h1 : 1 ∈ U := by
    change R₀ (M (E 1)) ∈ S
    rw [map_one, map_one, map_one]
    exact (S).one_mem
  filter_upwards [near L ho h1] with p hp w k hk
  have h := (FiniteAdelicGL.mem_standardIntegral_iff_local K n (R₀ (M (E (ofPlace F W (.inr p) k))))).mp
    (hp k hk) w.val
  rw [matrices] at h
  exact h

private theorem inserted :
    ∀ᶠ p in cofinite, ∀ (w : FinitePlacesAbove K p) g,
      g ∈ FiniteAdelicGL.localIntegral K n w.val → weilMatrixInclusion n e p w g ∈ L.L p := by
  let C := (fun y => (M).symm (AdelicGL.ofFinite K n y)) ''
    (S : Set (FiniteAdelicGL K n))
  have hc : IsCompact C := (FiniteAdelicGL.isCompact_standardIntegral K n).image
    ((M).symm.continuous.comp (AdelicGL.ofFinite K n).continuous)
  let U := {x : AdelicGroupPoints K G | ∀ v : FinitePlace F,
    atPlace F W (.inr v) ((E).symm x) ∈ L.L v}
  have ho : IsOpen U :=
    (AdelicLevels.isOpen_allFinite L.L (L.away ∅) (L.away_eq ∅)).preimage (E).symm.continuous
  have h1 : 1 ∈ U := by
    intro v
    rw [map_one, map_one]
    exact (L.L v).one_mem
  filter_upwards [above (F := F) hc ho h1] with p hp w g hg
  refine hp w ((coord n w.val).symm g) ?_ p
  refine ⟨FiniteAdelicGL.localInclusion K n w.val g,
    (FiniteAdelicGL.localInclusion_mem_standardIntegral K n w.val g).mpr hg, ?_⟩
  apply (M).injective
  rw [ContinuousMulEquiv.apply_symm_apply,
    GeneralLinearGroupPoints.adelicHomeomorph_ofPlace K n w.val]
  change AdelicGL.ofFinite K n (FiniteAdelicGL.localInclusion K n w.val g) =
    AdelicGL.ofFinite K n (FiniteAdelicGL.localInclusion K n w.val
      (coord n w.val ((coord n w.val).symm g)))
  rw [MulEquiv.apply_symm_apply]

/-- Away from finitely many base places the level projects into the integral
group and contains it under the single-place insertion. -/
theorem levels :
    ∀ᶠ p in cofinite, ∀ (w : FinitePlacesAbove K p),
      let i := weilMatrixInclusion n e p w
      let J := FiniteAdelicGL.localIntegral K n w.val
      (∀ g, E (ofPlace F W (.inr p) (i g)) =
        ofPlace K G (.inr w.val) ((coord n w.val).symm g)) ∧
      (∀ g, i g ∈ L.L p ↔ g ∈ J) ∧
      (∀ k ∈ L.L p, ∃ b ∈ J, ∀ g, Commute ((i b)⁻¹ * k) (i g)) := by
  filter_upwards [projected n e L, inserted n e L] with p hp hi w
  have hbelow : restrictPlace F K (.inr w.val) = .inr p :=
    congrArg Sum.inr (finitePlacesAbove_under p w)
  obtain ⟨_, hinc, hcomm⟩ := weilLocalFactors F K e _ _ hbelow
  let i := weilMatrixInclusion n e p w
  let d := coord n w.val
  let j := localProjection F K e (.inr p) (.inr w.val)
  have h (g) : E (ofPlace F W (.inr p) (i g)) =
      ofPlace K G (.inr w.val) (d.symm g) := hinc _
  refine ⟨h, fun g => ⟨fun hg => ?_, hi w g⟩, fun k hk => ?_⟩
  · have ht : d (atPlace K G (.inr w.val) (E (ofPlace F W (.inr p) (i g)))) ∈
        FiniteAdelicGL.localIntegral K n w.val := hp w _ hg
    rwa [h, atPlace_ofPlace_same, MulEquiv.apply_symm_apply] at ht
  · refine ⟨d (j k), hp w k hk, fun g => ?_⟩
    change Commute ((localInclusion F K e (.inr p) (.inr w.val) (d.symm (d (j k))))⁻¹ * k)
      (localInclusion F K e (.inr p) (.inr w.val) (d.symm g))
    rw [MulEquiv.symm_apply_apply]
    exact hcomm k _

end WeilLevels

theorem criticalWeil : CriticalWeilStatement.{α, β} := by
  intro F K _ _ _ _ _ _ r X _ _ A _ _ _ κ H std χ e
  rintro ⟨L, hL⟩ hξ hs
  have hf : StandardFactors H std χ.finiteUniformizerValue (ambientEquiv F K e).toMulEquiv := by
    dsimp only [StandardFactors]
    filter_upwards [WeilLevels.levels (r + 1) e L, hs] with p hp hsat hgood w
    obtain ⟨hins, hmem, hcomm⟩ := hp w
    refine ⟨weilMatrixInclusion (r + 1) e p w, hins, ?_, ?_, ?_, hsat hgood w⟩
    · intro g
      rw [← hL, ← FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K w.val r]
      exact hmem g
    · rw [← hL, ← FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K w.val r]
      exact hcomm
    · intro i
      let a := standardDiagonal (CompletionPadic.padicField w.val) r i
      rw [hξ, hins, GeneralLinearGroupPoints.adelicHomeomorph_ofPlace K (r + 1) w.val]
      let d := WeilLevels.coord (r + 1) w.val
      change (χ.finiteLocalDeterminant (r + 1) w.val (d (d.symm a)) : ℂ) =
        (χ.finiteUniformizerValue w.val : ℂ) ^ i.val
      rw [MulEquiv.apply_symm_apply, HeckeCharacter.finiteLocalDeterminant_standardDiagonal,
        Units.val_pow_eq_pow_val]
  refine ⟨hf, fun hsurj => ?_⟩
  obtain ⟨T, hT⟩ := canonicalWeilIsometry H.inductionData.hG
    (isConnectedReductive_generalLinear K (Fin (r + 1))) e
  exact criticalCoordinates H std χ.finiteUniformizerValue ⟨L, hL⟩ hsurj
    (ambientEquiv F K e).toMulEquiv T hT hf

end Langlands.Endoscopy.Tempered
