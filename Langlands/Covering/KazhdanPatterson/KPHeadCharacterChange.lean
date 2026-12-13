import Langlands.Covering.KazhdanPatterson.KPHeadCharacters

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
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

/-- An ascending tensor for a cuspidal segment suffices to realize its head. -/
theorem exists_kpHead_of_segmentTensor (hS : KPSegmentSocleHeadStatement.{0})
    (D : ∀ s, LocalSplitData (projection (G₀ s)))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (S : KPCuspidalSegment.{0, 0} hn hA K₀ H c D ε)
    (χ : Subgroup.center (G₀ S.val.degree).Extension →* ℂˣ)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle S.val.shape (fun i => K₀ (S.val.shape.size i)) H c) (G₀ S.val.degree)
      (MonoidHom.id (rootsOfUnity n F)) (S.val.shape.leviEmbedding F))
    (τ : KPGenuineLeviSmoothRep.{0, 0} (G₀ S.val.degree) (D S.val.degree).topology ε S.val.shape)
    (hτ : IsGenuineMetaplecticTensorProduct S.val.shape n (G₀ S.val.degree) hn (D S.val.degree) ε
      (fun i => K₀ (S.val.shape.size i)) H c m hA (fun i => D (S.val.shape.size i))
      S.val.length_pos S.val.factors χ τ) :
    ∃ L : KPFamilyRep K₀ H c ε D S.val.degree, IsKPSegmentHead hn hA K₀ H c D ε S.val χ L := by
  let Δ := S.val
  let : TopologicalSpace (G₀ Δ.degree).Extension := (D Δ.degree).topology
  have hconst := hS F n hζ hn hA H hH c hc ψ hψ D ε
  exact exists_kpSegmentHead_of_tensor hn hA K₀ H c D ε Δ m χ
    (fun σ σ' hs hs' => by
      obtain ⟨-, ⟨L, hL, -, -⟩⟩ := hconst Δ S.property.1.1 S.property.1.2 S.property.2 m χ σ σ' hs hs'
      exact ⟨L, hL⟩) τ hτ

/-- A genuine central character agreeing with the central character of a given head on
all scalar powers also occurs as the central character of a head of the same segment. -/
theorem exists_kpHead_of_agree_scalarPowers (hS : KPSegmentSocleHeadStatement.{0}) :
    ∀ (D : ∀ s, LocalSplitData (projection (G₀ s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    KPProductCalculus hn hA K₀ H c D ε →
    ∀ (S : KPCuspidalSegment.{0, 0} hn hA K₀ H c D ε)
      (χ χ' : Subgroup.center (G₀ S.val.degree).Extension →* ℂˣ)
      (L : KPFamilyRep K₀ H c ε D S.val.degree),
      IsKPSegmentHead hn hA K₀ H c D ε S.val χ L →
      (∀ a, χ' ⟨inl (G₀ S.val.degree) a, (G₀ S.val.degree).inl_mem_center a⟩ = ε.val a) →
      (∀ z : Fˣ, χ' ⟨scalarPowerLift (G₀ S.val.degree) n z,
        scalarPowerLift_mem_center (G₀ S.val.degree) n hA z⟩ =
        χ ⟨scalarPowerLift (G₀ S.val.degree) n z, scalarPowerLift_mem_center (G₀ S.val.degree) n hA z⟩) →
      ∃ L' : KPFamilyRep K₀ H c ε D S.val.degree, IsKPSegmentHead hn hA K₀ H c D ε S.val χ' L' := by
  intro D ε hcalc S χ χ' L hL hg he
  note_term hprod := hcalc.inducing_of_agree_scalarPowers S χ χ' L hL hg he
  refine hprod.elim fun m h => h.elim fun τ' hτ' => ?_
  exact exists_kpHead_of_segmentTensor hζ hn hA H hH c hc ψ hψ hS D ε S χ' m τ' hτ'

end Langlands.KazhdanPatterson
