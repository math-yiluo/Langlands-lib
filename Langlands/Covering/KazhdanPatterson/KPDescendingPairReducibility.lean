import Langlands.Covering.KazhdanPatterson.KPTwoBlocksUniformTransport
import Langlands.Covering.KazhdanPatterson.KPRealPowerTwistComparisons
import Langlands.Covering.KazhdanPatterson.KPRealTwistTransport
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductBlockIso
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductRealTwist
import Langlands.Covering.KazhdanPatterson.KPTwoBlockCuspidalReducibilityProof
import Langlands.Covering.KazhdanPatterson.KPTwoBlockWeylConjugateProof
import Langlands.Covering.KazhdanPatterson.KPTwoBlockSwapIrreducibilityProof

/-! # Reducible descending pairs on a Kazhdan–Patterson cuspidal line -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))

set_option quotPrecheck false

local notation "KK" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "GG" => fun s =>
  (steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)

/-- The real determinant twist `ρ ν ^ s` of a genuine representation of the Kazhdan–Patterson
cover of rank `r`. -/
def kpLineTwist {r : ℕ} (s : ℝ) (ρ : KPFamilyRep (KK) H c ε D r) : KPFamilyRep (KK) H c ε D r :=
  letI := (D r).topology
  (kpRealPowerTwist (inl ((GG) r)) (projection ((GG) r)) (D r).continuous_projection
    (projection_inl ((GG) r)) ε s).obj ρ

set_option maxHeartbeats 4000000 in
include hH hψ in
/-- **Descending pairs on a cuspidal line.** Let `ρ` be an irreducible quasicuspidal genuine
representation of the Kazhdan–Patterson cover of rank `r`, and suppose some metaplectic tensor
product of `(ρ, ρ ν ^ s)` on the shape `(r, r)` has reducible normalized induction. Then for every
real `x`, some metaplectic tensor product of `(ρ ν ^ (x + s), ρ ν ^ x)` on the shape `(r, r)` has
reducible normalized induction. -/
theorem hasReducibleTensorInduction_descending {r : ℕ} (h : 0 < r)
    (ρ : KPFamilyRep (KK) H c ε D r) (hirr : letI := (D r).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D r).topology; IsKPQuasicuspidal ((GG) r) (D r) hn ρ.obj.representation)
    (s x : ℝ)
    (hred : HasReducibleTensorInduction (KK) hn H c ε D hA (Shahidi.twoBlocks r r h h)
      Nat.zero_lt_two (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) h h ρ
        (kpLineTwist H hn hA c hc ψ ε D s ρ))) :
    HasReducibleTensorInduction (KK) hn H c ε D hA (Shahidi.twoBlocks r r h h) Nat.zero_lt_two
      (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) h h
        (kpLineTwist H hn hA c hc ψ ε D (x + s) ρ) (kpLineTwist H hn hA c hc ψ ε D x ρ)) := by
  obtain ⟨m, ω, τ, hτ, ht⟩ := hred
  let B := Shahidi.twoBlocks r r h h
  let : TopologicalSpace ((GG) r).Extension := (D r).topology
  let : TopologicalSpace ((GG) (r + r)).Extension := (D (r + r)).topology
  have hirrs : (kpLineTwist H hn hA c hc ψ ε D s ρ).obj.IsIrreducible :=
    (kpRealPowerTwist_isIrreducible_iff (inl ((GG) r)) (projection ((GG) r))
      (D r).continuous_projection (projection_inl ((GG) r)) ε s ρ).mpr hirr
  have hqs : IsKPQuasicuspidal ((GG) r) (D r) hn
      (kpLineTwist H hn hA c hc ψ ε D s ρ).obj.representation :=
    (isKPQuasicuspidal_realPowerTwist_iff ((GG) r) (D r) hn s ρ.obj.representation).mpr hq
  obtain ⟨_, g, hg, hg', _⟩ := kpTwoBlockCuspidalReducibility F n hζ hn hA H hH c hc ψ hψ D ε r r
    h h ρ (kpLineTwist H hn hA c hc ψ ε D s ρ) hirr hirrs hq hqs m ω τ hτ ht
  obtain ⟨X, _, hX, _⟩ := kpTwoBlockWeylConjugate F n hζ hn hA H hH c hc ψ hψ D ε r h ρ
    (kpLineTwist H hn hA c hc ψ ε D s ρ) hirr hirrs m ω τ hτ g hg hg'
  have hXI : ¬ ((kpNormalizedInduction ((GG) (r + r)) (D (r + r)) hn ε B).obj X).obj.IsIrreducible :=
    fun hI => ht ((kpTwoBlockSwapIrreducibility F n hζ hn hA H hH c hc ψ hψ D ε r h ρ
      (kpLineTwist H hn hA c hc ψ ε D s ρ) hirr hirrs hq hqs m m ω τ X hτ hX).mpr hI)
  let τ' := (coveredLeviBlockRealPowerTwist B ((GG) (r + r)) (D (r + r)) ε (fun _ => x)).obj X
  let ω' := (coveredLeviBlockRealPowerCharacter B ((GG) (r + r)) (fun _ => x)).comp
    (Subgroup.inclusion (center_le_leviPreimage B ((GG) (r + r)))) * ω
  have hτ' := IsGenuineMetaplecticTensorProduct.blockRealPowerTwist B ((GG) (r + r))
    (D (r + r)) ε n hn (fun i => (KK) (B.size i)) H c m hA (fun i => D (B.size i))
    Nat.zero_lt_two (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) h h
      (kpLineTwist H hn hA c hc ψ ε D s ρ) ρ) (fun _ => x) ω X hX
  refine ⟨m, ω', τ', ?_, fun hI => hXI
    ((kpNormalizedInduction_isIrreducible_blockRealPowerTwist_const_iff
      ((GG) (r + r)) (D (r + r)) hn B ε x X).mp hI)⟩
  apply IsGenuineMetaplecticTensorProduct.of_block_isos B n ((GG) (r + r)) hn (D (r + r)) ε
    (fun i => (KK) (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two _ hτ'
  intro i
  refine Fin.cases (n := 1) ?_ (fun j => ?_) i
  · exact kpRealPowerTwistAddIso (inl ((GG) r)) (projection ((GG) r)) (D r).continuous_projection
      (projection_inl ((GG) r)) ε x s ρ
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact Iso.refl _

end Langlands.KazhdanPatterson
