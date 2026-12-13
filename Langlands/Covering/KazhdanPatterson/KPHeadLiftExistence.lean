import Langlands.Covering.KazhdanPatterson.KPHeadLiftScalars
import Langlands.Covering.KazhdanPatterson.KPHeadCharacterChange

/-! # Realizing the head at a compatible central character -/

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)
open AllFieldBZ.LocalFieldPackage.TopologicalData (Segment IsSegmentHead)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

variable [NeZero n] [CharZero F] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)

include hH hψ

local notation "K₀" => fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "G₀" => fun s : ℕ => CentralTwoCocycle.pointwiseMul (K₀ s) (determinantTwist H c)

set_option maxHeartbeats 45000 in
/-- Given a lift for every head of the segment, the restriction of any head's central
character to scalar powers is known. Thus one may prescribe any genuine character with
this restriction. -/
theorem exists_kpHead_of_lift (hFK : KPMetaplecticCorrespondenceStatement)
    (hu : KPLinearLiftUniquenessStatement) (D : ∀ s, LocalSplitData (projection (G₀ s)))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    (S : KPCuspidalSegment.{0, 0} hn hA K₀ H c D ε)
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear S.val.degree F) W) (ω : Fˣ →* ℂˣ)
    (hπ : JacquetLanglands.IsEssentiallySquareIntegrable π)
    (hω : HasScalarCharacter π GeneralLinear.scalar ω) (ht : ∀ ζ : rootsOfUnity n F, ω ζ = 1)
    (hx : ∀ (χ : Subgroup.center (G₀ S.val.degree).Extension →* ℂˣ)
      (L : KPFamilyRep K₀ H c ε D S.val.degree), IsKPSegmentHead hn hA K₀ H c D ε S.val χ L →
      IsKPCharacterLift hn (K₀ S.val.degree) H c (D S.val.degree) ε
        (letI := (D S.val.degree).topology; L.obj.representation) π)
    (ωt : Subgroup.center (G₀ S.val.degree).Extension →* ℂˣ)
    (hg : ∀ a, ωt ⟨inl (G₀ S.val.degree) a, (G₀ S.val.degree).inl_mem_center a⟩ = ε.val a)
    (he : ∀ z : Fˣ, ωt ⟨scalarPowerLift (G₀ S.val.degree) n z,
      scalarPowerLift_mem_center (G₀ S.val.degree) n hA z⟩ = ω z) :
    ∃ L : KPFamilyRep K₀ H c ε D S.val.degree, IsKPSegmentHead hn hA K₀ H c D ε S.val ωt L := by
  note_term hy := KPCuspidalSegment.exists_socle_head_hilbertFamily hζ H hH hn hA c hc ψ hψ
    D ε kpSegmentSocleHead S
  refine hy.elim fun χ hy => hy.elim fun _ hz => hz.elim fun L hh => ?_
  note_term hL := hh.2
  note_term hcomp := kpScalarPower_of_head_lift hζ hn hA H hH c hc ψ hψ hFK hu D ε S
    π ω hπ hω ht χ L hL (hx χ L hL)
  note_term hchange := exists_kpHead_of_agree_scalarPowers hζ hn hA H hH c hc ψ hψ
    kpSegmentSocleHead D ε hcalc S χ ωt L hL hg
  exact hchange fun z => (he z).trans (hcomp z).symm

end Langlands.KazhdanPatterson
