import Langlands.Covering.KazhdanPatterson.KPRankTwoPlaceProjection
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitHeightInterval
import Langlands.Global.ArthurTruncationCentralTranslation
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise Classical
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.Global.ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} (hi : IsMaximalSplitTorus i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "H" => AdelicGroupPoints F G
open NumberField Filter
open private toA0_add from Langlands.Global.ArthurTruncationCentralTranslation

local instance : DecidableEq (Place F) := Classical.decEq _

private theorem hasSum_placePart {P : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine P.X.left] (f : AdelicGroupPoints F P → ℝ) (hf : Continuous f)
    (hadd : ∀ a b, f (a * b) = f a + f b) (x : AdelicGroupPoints F P) :
    HasSum (fun v => f (placePart F P v x)) (f x) := by
  have hone : f 1 = 0 := by simpa using (hadd 1 1).symm
  have he (s : Finset (Place F)) :
      f (truncate F P s x) = ∑ v ∈ s, f (placePart F P v x) := by
    induction s using Finset.induction_on with
    | empty => rw [truncate_empty, hone, Finset.sum_empty]
    | @insert v s hv ih =>
      rw [truncate_insert F P s x v hv, hadd, ih, Finset.sum_insert hv]
      rfl
  exact ((hf.tendsto x).comp (tendsto_truncate F P x)).congr he

variable (α : characterLattice T) (Y : V T)
local notation "z" => cutoffCoordinate hi hK hρ α Y
local notation "P₀" => Standard.parabolicScheme i ν ∅
local notation "j₀" => map F P₀ G (Standard.parabolicHom i ν ∅)

/-- Contribution to the normalized height from the component at `v`. -/
def placeCutoffCoordinate (v : Place F) (x : H) : ℝ := z (placePart F G v x)

local notation "z₀" => placeCutoffCoordinate hi hK hρ α Y

theorem continuous_placeCutoffCoordinate (v : Place F) : Continuous (z₀ v) :=
  (continuous_cutoffCoordinate hi hK hρ α Y).comp (placePart F G v).continuous

theorem cutoffCoordinate_mul_right (x : H) {k : H} (hk : k ∈ K) : z (x * k) = z x := by
  simp only [cutoffCoordinate, height, hK.height_mul_right x hk]

private theorem cutoffCoordinate_add (a b : AdelicGroupPoints F P₀) :
    z (j₀ (a * b)) = z (j₀ a) + z (j₀ b) := by
  simp only [cutoffCoordinate, height, map_mul, hK.height_map_mul, hK.height_map, toA0_add,
    eval_eq_pair, map_add, add_div]

theorem cutoffCoordinate_of_mem {x : H} (hx : x ∈ K) : z x = 0 := by
  have hone : z 1 = 0 := by simpa using (cutoffCoordinate_add hi hK hρ α Y 1 1).symm
  simpa only [one_mul, hone] using cutoffCoordinate_mul_right hi hK hρ α Y 1 hx

variable (hmax : IsMaximalCompactSubgroup F G K)
include hmax

theorem hasSum_placeCutoffCoordinate (x : H) : HasSum (fun v => z₀ v x) (z x) := by
  obtain ⟨y, k, hk, rfl⟩ := hK.exists_eq x
  rw [cutoffCoordinate_mul_right hi hK hρ α Y _ hk]
  have hs := hasSum_placePart (fun a => z (j₀ a))
    ((continuous_cutoffCoordinate hi hK hρ α Y).comp (j₀).continuous)
    (cutoffCoordinate_add hi hK hρ α Y) y
  refine hs.congr_fun ?_
  intro v
  rw [placeCutoffCoordinate, map_mul, placePart_map,
    cutoffCoordinate_mul_right hi hK hρ α Y _ (placePart_mem hmax v hk)]

theorem eventually_placeCutoffCoordinate_eq_zero [LocallyOfFiniteType G.X.hom]
    {A : Set H} (hA : IsCompact A) : ∀ᶠ v : Place F in cofinite, ∀ x ∈ A, z₀ v x = 0 := by
  filter_upwards [eventually_placePart_mem hmax hA] with v hv x hx
  exact cutoffCoordinate_of_mem hi hK hρ α Y (hv x hx)

end Langlands.KazhdanPatterson.RankTwoMoments
