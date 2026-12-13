import Langlands.Covering.KazhdanPatterson.KPSegmentEssentialSquareIntegrabilityProof
import Langlands.Covering.KazhdanPatterson.KPLinearHeadLifts
import Langlands.Covering.KazhdanPatterson.KPHeadCharacters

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

omit hH hψ [CharZero F] in
/-- The properties of the linear representation needed to compare lifts survive rank transport. -/
theorem kpLinearProperties_reindex {r s : ℕ} (h : r = s)
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear s F) W) (ω : Fˣ →* ℂˣ)
    (hs : JacquetLanglands.IsEssentiallySquareIntegrable π)
    (hω : HasScalarCharacter π GeneralLinear.scalar ω) :
    let π' := π.comp (GeneralLinear.reindex (finCongr h)).toMonoidHom
    JacquetLanglands.IsEssentiallySquareIntegrable π' ∧ HasScalarCharacter π' GeneralLinear.scalar ω := by
  subst r
  rw [GeneralLinear.reindex_finCongr_rfl]
  exact ⟨hs, hω⟩

set_option maxHeartbeats 45000 in
/-- The central character of a covering segment head agrees on scalar powers with
the scalar character of its linear lift. -/
theorem kpScalarPower_of_head_lift (hFK : KPMetaplecticCorrespondenceStatement)
    (hu : KPLinearLiftUniquenessStatement) (D : ∀ s, LocalSplitData (projection (G₀ s)))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (S : KPCuspidalSegment.{0, 0} hn hA K₀ H c D ε)
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear S.val.degree F) W) (ω : Fˣ →* ℂˣ)
    (hπ : JacquetLanglands.IsEssentiallySquareIntegrable π)
    (hω : HasScalarCharacter π GeneralLinear.scalar ω) (ht : ∀ ζ : rootsOfUnity n F, ω ζ = 1)
    (χ : Subgroup.center (G₀ S.val.degree).Extension →* ℂˣ)
    (L : KPFamilyRep K₀ H c ε D S.val.degree) (hL : IsKPSegmentHead hn hA K₀ H c D ε S.val χ L)
    (hx : IsKPCharacterLift hn (K₀ S.val.degree) H c (D S.val.degree) ε
      (letI := (D S.val.degree).topology; L.obj.representation) π) :
    ∀ z : Fˣ, χ ⟨scalarPowerLift (G₀ S.val.degree) n z,
      scalarPowerLift_mem_center (G₀ S.val.degree) n hA z⟩ = ω z := by
  let r := S.val.degree
  let := (D r).topology
  let := (D r).isTopologicalGroup
  let Q := (G₀ r).Extension ⧸ Subgroup.center (G₀ r).Extension
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  have hs : ∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ :=
    fun μ _ => kpSegmentEssentialSquareIntegrability F n hζ hn hA H hH c hc ψ hψ D ε S μ χ L hL
  note_term hχ := IsKPSegmentHead.hasCentralCharacter hn hA K₀ H c D ε hL
  exact scalarPowerLift_character_of_lift hζ hn hA H hH S.val.degree_pos c
    (hc r) (ψ r) (hψ r) (D r) ε L hFK hu χ π ω hs hχ hπ hω ht hx

end Langlands.KazhdanPatterson
