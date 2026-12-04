import Langlands.Covering.KazhdanPatterson.KPSegment
import Langlands.Covering.KazhdanPatterson.KPRealTwistTransport
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductBlockIso
import Langlands.Covering.KazhdanPatterson.KPRealPowerTwistComparisons

/-! # Real determinant twists and the genuine cuspidal reducibility exponent -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe uA uF uG uV

section ReducibilityExponent

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r : ℕ, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "Cover" r => CentralTwoCocycle.pointwiseMul (K r) (determinantTwist H c)

set_option maxHeartbeats 1200000 in
/-- The positive reducibility exponent is preserved by a real determinant twist of the base. -/
theorem IsKPReducibilityExponent.realPowerTwist {r : ℕ} {hr : 0 < r}
    {V : KPGenuineSmoothRep.{uV, uF} (Cover r) (D r).topology ε} {s : ℝ}
    (hs : IsKPReducibilityExponent hn hA K H c D ε hr V s) (a : ℝ) :
    IsKPReducibilityExponent hn hA K H c D ε hr
      (letI := (D r).topology
       (kpRealPowerTwist (inl (Cover r)) (projection (Cover r)) (D r).continuous_projection
          (projection_inl (Cover r)) ε a).obj V) s := by
  let := (D r).topology
  let Tw := kpRealPowerTwist (inl (Cover r)) (projection (Cover r)) (D r).continuous_projection
    (projection_inl (Cover r)) ε
  refine ⟨hs.1, fun m t ω τ hτ => ?_⟩
  let B := Shahidi.twoBlocks r r hr hr
  let Rep := fun i => KPGenuineSmoothRep.{uV, uF} (Cover i) (D i).topology ε
  let factors := twoBlocksFamily (T := Rep) hr hr ((Tw a).obj V) ((Tw t).obj ((Tw a).obj V))
  let original := twoBlocksFamily (T := Rep) hr hr V ((Tw t).obj V)
  let τ₀ := (coveredLeviBlockRealPowerTwist B (Cover (r + r)) (D (r + r)) ε (fun _ => -a)).obj τ
  let ω₀ := (coveredLeviBlockRealPowerCharacter B (Cover (r + r)) (fun _ => -a)).comp
    (Subgroup.inclusion (center_le_leviPreimage B (Cover (r + r)))) * ω
  have htw := IsGenuineMetaplecticTensorProduct.blockRealPowerTwist B (Cover (r + r)) (D (r + r)) ε
    n hn (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two
    factors (fun _ => -a) ω τ hτ
  let addTw (x y : ℝ) (W : Rep r) :
      (Tw x).obj ((Tw y).obj W) ≅ (Tw (x + y)).obj W :=
    kpRealPowerTwistAddIso (inl (Cover r)) (projection (Cover r))
      (D r).continuous_projection (projection_inl (Cover r)) ε x y W
  have hfac (i : Fin 2) :
      letI := (D (B.size i)).topology
      kpBlockRealPowerTwist B ε (fun j => K (B.size j)) H c (fun j => D (B.size j))
        factors (fun _ => -a) i ≅ original i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact kpRealPowerTwistNegCancelIso (inl (Cover r)) (projection (Cover r))
        (D r).continuous_projection (projection_inl (Cover r)) ε a V
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change (Tw (-a)).obj ((Tw t).obj ((Tw a).obj V)) ≅ (Tw t).obj V
      have e := addTw (-a) t ((Tw a).obj V) ≪≫ addTw (-a + t) a V
      have ht : -a + t + a = t := by ring
      simpa only [ht] using e
  have hT := IsGenuineMetaplecticTensorProduct.of_block_isos B n (Cover (r + r)) hn (D (r + r)) ε
    (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two hfac htw
  have hI := kpNormalizedInduction_isIrreducible_blockRealPowerTwist_const_iff (Cover (r + r))
    (D (r + r)) hn B ε (-a) τ
  exact (not_congr hI.symm).trans (hs.2 m t ω₀ τ₀ hT)

end ReducibilityExponent

end Langlands.KazhdanPatterson
