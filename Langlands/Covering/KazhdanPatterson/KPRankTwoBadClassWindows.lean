import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitAffineOrbit
import Langlands.Covering.KazhdanPatterson.KPRankTwoCoverClassPeriod
import Langlands.TraceFormula.AdelicRegularConjugacy
import Langlands.TraceFormula.AdelicRegularCentralizerCompact
import Langlands.TraceFormula.TwistedSupportCompact

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
  Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
open Filter
open scoped _root_.Topology CompactlySupported
open private root_coroot_eval from Langlands.Covering.KazhdanPatterson.KPRankTwoSplitHeightLine
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 5000000
variable (F : Type) [Field F] [NumberField F]
local notation "𝕜" => CommRingCat.of F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) 𝕜
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
local notation "hG" => (StandardParabolicFamily.connectedReductive 𝓕)
local notation "hi" => (StandardParabolicFamily.maximalSplit 𝓕)
local notation "D" => (StandardParabolicFamily.coroots 𝓕)
local notation "α₀" => Subtype.val (borelRoot F)
local notation "Y" => corootVector D α₀
local notation "T" => StandardParabolicFamily.T 𝓕
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Δ" => adelicDeterminantNormOneRational F 2
attribute [local irreducible] family
variable {K : Subgroup (AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family F 2).i (family F 2).ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F (family F 2).i (family F 2).ν ∅))
local notation "C" => splitQuotientCutoff F hK hρ
local notation "Z" => ordinaryDiagonal F
local notation "Λ" => Subgroup.subgroupOf Δ Z
local notation "π₀" => leftQuotientMap Λ
local notation "R₀" => kpTraceNormOneEmbedding F 2
local notation "δ" => diagonalMatrixUnits (n := Fin 2) F
private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space

/-- A diagonal element whose $n$th power cancels the degree of $t$ for nonzero $n$. -/
def diagonalDegreeCorrection (n : ℕ) (t : Z) : Z :=
  diagonalFlow F (-diagonalDegree F t / n)

theorem diagonalDegree_pow (y : Z) (n : ℕ) : diagonalDegree F (y ^ n) = n * diagonalDegree F y := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul]
    exact diagonalDegree_rational F (Λ).one_mem
  | succ n ih => rw [pow_succ,diagonalDegree_mul,ih,Nat.cast_succ,add_mul,one_mul]

theorem diagonalDegree_correction (n : ℕ) [NeZero n] (t : Z) :
    diagonalDegree F (diagonalDegreeCorrection F n t ^ n * t) = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [diagonalDegree_mul,diagonalDegree_pow,diagonalDegreeCorrection,diagonalDegree_flow,
    mul_div_cancel₀ _ hn,neg_add_cancel]

/-- On an ordinary regular split orbit the window is eventually invariant on the
specified compact range of conjugates under every degree-zero diagonal translation. -/
theorem eventually_split_window (b : H) (s : Fin 2 → Fˣ) (hs : Function.Injective s)
    {A : Set (↥N)} (hA : IsCompact A) :
    ∀ᶠ r : ℝ in atTop, ∀ t : Z, diagonalDegree F t = 0 →
      ∀ g : N, g⁻¹ * R₀ (δ s) * g ∈ A →
        (leftQuotientMap Δ (t.val * g) ∈ C b r ↔ leftQuotientMap Δ g ∈ C b r) := by
  obtain ⟨S,hS,h⟩ := exists_compact_split_conjugators F s hs hA
  filter_upwards [diagonalFibreMap_preimage F hK hρ b hS] with r hr
  intro t ht g hg
  obtain ⟨x,hx,hxg⟩ := h g hg
  let a : Z := ⟨g * x⁻¹,(LeftCosetSpace.mk_eq_mk_iff Z x g).mp hxg⟩
  have hgx : g = a.val * x := (inv_mul_cancel_right _ _).symm
  rw [hgx,← mul_assoc]
  change π₀ (t * a) ∈ diagonalFibreMap F x ⁻¹' C b r ↔ π₀ a ∈ diagonalFibreMap F x ⁻¹' C b r
  rw [hr x hx, Set.mem_preimage, Set.mem_preimage,diagonalQuotientDegree_mk,
    diagonalQuotientDegree_mk,diagonalDegree_mul,ht,zero_add]

/-- Compact sets of ordinary representatives enter the window uniformly. -/
theorem eventually_subset_splitQuotientCutoff (b : H) {A : Set (↥N)} (hA : IsCompact A) :
    ∀ᶠ r : ℝ in atTop, ∀ g ∈ A, leftQuotientMap Δ g ∈ C b r := by
  have hα := simpleRoots_singleton (𝓕) (borelRoot F) (borelRoot_unique F)
  have hY : 0 < RealTorusSpace.eval (T) α₀ Y := by rw [root_coroot_eval]; norm_num
  obtain ⟨c,hc⟩ := exists_commonCuspHeight hG hi (𝓕).generic hK hρ Y (by simpa [hα] using hY)
  filter_upwards [eventually_subset_heightCutoff hi hK hρ α₀ Y hα hY hc
    (hA.image (continuous_translatedBase F b))] with r hr
  exact fun g hg => (mem_splitQuotientCutoff F hK hρ b r g).mpr (hr (Set.mem_image_of_mem _ hg))

variable [LocallyCompactSpace (AdelicGL.determinantNormOne F 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne F 2)]

/-- For a regular elliptic element, all conjugators giving a conjugate in a
fixed compact set eventually lie in the window modulo the rational group. -/
theorem eventually_elliptic_window (b : H) (x : RationalGL F 2) (hx : IsRegularElliptic x)
    {A : Set (↥N)} (hA : IsCompact A) :
    ∀ᶠ r : ℝ in atTop, ∀ g : N, g⁻¹ * R₀ x * g ∈ A → leftQuotientMap Δ g ∈ C b r := by
  have hcpt := adelicRegularCentralizerCompactQuotient F 2 x hx.2 hx.1
  have hclosed := isClosed_normOneRationalConjugacyOrbit F 2 (by decide) x hx.1 (R₀ x) rfl
  obtain ⟨S,hS,h⟩ := exists_isCompact_twistedConj_mem Δ (ContinuousMulEquiv.refl N)
    (R₀ x) hcpt hclosed hA
  filter_upwards [eventually_subset_splitQuotientCutoff F hK hρ b hS] with r hr
  intro g hg
  obtain ⟨a,ha,y,hy,rfl⟩ := h g hg
  rw [show leftQuotientMap Δ (a * y) = leftQuotientMap Δ y from
    LeftCosetSpace.mk_subgroup_mul Δ ⟨a,ha⟩ y]
  exact hr y hy

end Langlands.KazhdanPatterson.RankTwoMoments
