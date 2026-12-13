import Langlands.Covering.KazhdanPatterson.KPSegmentInducingData
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductExistence
import Langlands.Covering.KazhdanPatterson.KPMultisegmentSelectedProducts
import Langlands.Covering.KazhdanPatterson.KPProductExchangeStep
import Langlands.Tactic.KernelApplication

/-! # Segment representations for a fixed character -/

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

section General

variable [NeZero n] {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "G" => fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- The extension of a central character away from scalar powers does not affect
whether the tensor product exists. -/
theorem KPProductCalculus.tensor_of_agree_scalarPowers (hcalc : KPProductCalculus hn hA K H c D ε)
    {r : ℕ} (B : GeneralLinear.BlockShape r) (hB : 0 < B.length) (hr : 0 < r)
    (π : ∀ i : Fin B.length, KPGenuineSmoothRep.{0, 0} (G (B.size i)) (D (B.size i)).topology ε)
    (hirr : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c) (G r)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (χ χ' : Subgroup.center (G r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{0, 0} (G r) (D r).topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε (fun i => K (B.size i)) H c m
      hA (fun i => D (B.size i)) hB π χ τ)
    (hg : ∀ a, χ' ⟨inl (G r) a, (G r).inl_mem_center a⟩ = ε.val a)
    (he : ∀ z : Fˣ, χ' ⟨scalarPowerLift (G r) n z, scalarPowerLift_mem_center (G r) n hA z⟩ =
        χ ⟨scalarPowerLift (G r) n z, scalarPowerLift_mem_center (G r) n hA z⟩) :
    ∃ τ' : KPGenuineLeviSmoothRep.{0, 0} (G r) (D r).topology ε B,
      IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε (fun i => K (B.size i)) H c m
        hA (fun i => D (B.size i)) hB π χ' τ' := by
  obtain ⟨m₀, hm₀⟩ := hcalc.mapData r hr B
  have hv := kpTensor_centralCharacter_values (hn := hn) (hA := hA) (D := D) (K := K)
    (H := H) (c := c) (ε := ε) B hB hr m₀ hm₀
    hcalc.skew hcalc.radical hcalc.torus π hirr m χ τ hτ
  exact exists_kpTensor_of_centralCharacter_values (hn := hn) (hA := hA) (D := D) (K := K)
    (H := H) (c := c) (ε := ε) B
    hB hr m₀ hm₀ hcalc.skew hcalc.radical hcalc.torus π hirr m χ'
    ⟨hg, fun z => (congrArg Units.val (he z)).trans (hv.2 z)⟩

theorem KPProductCalculus.inducing_of_agree_scalarPowers (hcalc : KPProductCalculus hn hA K H c D ε) :
    ∀ (S : KPCuspidalSegment.{0, 0} hn hA K H c D ε)
      (χ χ' : Subgroup.center (G S.val.degree).Extension →* ℂˣ)
      (L : KPFamilyRep K H c ε D S.val.degree),
      IsKPSegmentHead hn hA K H c D ε S.val χ L →
      (∀ a, χ' ⟨inl (G S.val.degree) a, (G S.val.degree).inl_mem_center a⟩ = ε.val a) →
      (∀ z : Fˣ, χ' ⟨scalarPowerLift (G S.val.degree) n z,
        scalarPowerLift_mem_center (G S.val.degree) n hA z⟩ =
        χ ⟨scalarPowerLift (G S.val.degree) n z, scalarPowerLift_mem_center (G S.val.degree) n hA z⟩) →
      ∃ (m : NormalizedTwoCocycle.MapData
        (blockLeviCocycle S.val.shape (fun i => K (S.val.shape.size i)) H c) (G S.val.degree)
        (MonoidHom.id (rootsOfUnity n F)) (S.val.shape.leviEmbedding F))
        (τ : KPGenuineLeviSmoothRep.{0, 0} (G S.val.degree) (D S.val.degree).topology ε S.val.shape),
      IsGenuineMetaplecticTensorProduct S.val.shape n (G S.val.degree) hn (D S.val.degree) ε
        (fun i => K (S.val.shape.size i)) H c m hA (fun i => D (S.val.shape.size i))
        S.val.length_pos S.val.factors χ' τ := by
  intro S χ χ' L hL hg he
  let Δ := S.val
  have hirr (i : Fin Δ.shape.length) :
      letI := (D (Δ.shape.size i)).topology; (Δ.factors i).obj.IsIrreducible :=
    Δ.member_isIrreducible i S.property.1.1
  refine hL.elim fun m h => h.elim fun τ ht => ⟨m, ?_⟩
  exact hcalc.tensor_of_agree_scalarPowers Δ.shape Δ.length_pos Δ.degree_pos
    Δ.factors hirr m χ χ' τ ht.1 hg he

end General

variable [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)

include hH hψ

local notation "K₀" => fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "G₀" => fun s : ℕ => CentralTwoCocycle.pointwiseMul (K₀ s) (determinantTwist H c)

/-- The socle used in the Jacquet formulas exists with the central character of the head. -/
theorem kpSocle_of_head (hS : KPSegmentSocleHeadStatement.{0})
    (D : ∀ s, LocalSplitData (projection (G₀ s)))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (S : KPCuspidalSegment.{0, 0} hn hA K₀ H c D ε)
    (χ : Subgroup.center (G₀ S.val.degree).Extension →* ℂˣ)
    (L : KPGenuineSmoothRep.{0, 0} (G₀ S.val.degree) (D S.val.degree).topology ε)
    (hL : IsKPSegmentHead hn hA K₀ H c D ε S.val χ L) :
    ∃ Z : KPGenuineSmoothRep.{0, 0} (G₀ S.val.degree) (D S.val.degree).topology ε,
      IsKPSegmentSocle hn hA K₀ H c D ε S.val χ Z := by
  let Δ := S.val
  let : TopologicalSpace (G₀ Δ.degree).Extension := (D Δ.degree).topology
  have hconst := hS F n hζ hn hA H hH c hc ψ hψ D ε
  exact IsKPSegmentHead.exists_kpSegmentSocle hn hA K₀ H c D ε Δ χ
    (fun m τ τ' ht ht' => by
      obtain ⟨⟨Z, hZ, -, -⟩, -⟩ := hconst Δ S.property.1.1 S.property.1.2 S.property.2
        m χ τ τ' ht ht'
      exact ⟨Z, hZ⟩) L hL

end Langlands.KazhdanPatterson
