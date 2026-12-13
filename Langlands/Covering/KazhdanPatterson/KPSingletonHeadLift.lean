import Langlands.Covering.KazhdanPatterson.KPWeakCharacterLift
import Langlands.Covering.KazhdanPatterson.KPCuspidalLiftExponentStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadSquareIntegrableStatement
import Langlands.Representation.Classification.SegmentConstituentCentralCharacterProof

/-! # Linear twists and singleton covering segments -/

namespace Langlands.KazhdanPatterson

open scoped NNReal
open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (HasScalarCharacter hasScalarCharacter_twist)
open AllFieldBZ.LocalFieldPackage.TopologicalData (Segment IsSegmentHead)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- The order condition on the base suffices for triviality of the scalar character
on `μₙ` for every real translate of the linear segment. -/
theorem exists_trivial_scalarCharacter_twist (hGL : AllFieldBZ.SegmentHeadSquareIntegrableStatement) :
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
    ∀ (Δ : Segment.{0, 0} T)
    (A : GeneralLinear.SupercuspidalRep.{0, 0} (F := F) (n := Δ.rank)),
    Δ.base.IsRepresentedBy A → ∀ ωρ : Fˣ →* ℂˣ,
    HasScalarCharacter A.obj.representation GeneralLinear.scalar ωρ →
    (∀ ζ : rootsOfUnity n F, ωρ ζ ^ Δ.length = 1) →
    ∀ (t : ℝ) (π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ.degree F)),
    IsSegmentHead T (Δ.twist t) π →
    ∃ ω : Fˣ →* ℂˣ, HasScalarCharacter π.representation GeneralLinear.scalar ω ∧
      ∀ ζ : rootsOfUnity n F, ω ζ = 1 := by
  intro T Δ A hA ωρ hω hpow t π hπ
  let χ : GeneralLinear Δ.rank F →* ℂˣ := T.determinantPowerCharacter Δ.rank t
  let At := GeneralLinear.SupercuspidalRep.twist χ
    (T.isOpen_ker_determinantPowerCharacter Δ.rank t)
    (T.ker_determinant_le_ker_determinantPowerCharacter Δ.rank t) A
  have hAt : (Δ.twist t).base.IsRepresentedBy At := by
    change _ = T.supercuspidalClassRealPowerTwist Δ.rank t Δ.base.cls
    rw [← show A.isoClass = Δ.base.cls from hA]
    rfl
  obtain ⟨ω, hω', hζ⟩ := (hGL F).2.2.1 (Δ.twist t) At hAt _
    (hasScalarCharacter_twist χ hω) π hπ
  refine ⟨ω, hω', fun ζ => ?_⟩
  let ν : GeneralLinear Δ.rank F →* ℝ≥0ˣ := T.determinantNorm Δ.rank
  have he : χ (GeneralLinear.scalar ζ.val) = 1 := by
    apply ker_le_realPowerCharacter_ker ν t
    rw [MonoidHom.mem_ker, ← pow_eq_one_iff_left (NeZero.ne n), ← map_pow, ← map_pow,
      (mem_rootsOfUnity _ _).mp ζ.property, map_one, map_one]
  refine (hζ n (NeZero.pos n) ζ).trans ?_
  change (ωρ ζ * χ (GeneralLinear.scalar ζ.val)) ^ Δ.length = 1
  rw [he, mul_one]
  exact hpow ζ

variable [CharZero F] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)

include hH hψ

set_option maxHeartbeats 1300000 in
/-- The head of a singleton covering segment lifts to the head of the corresponding
linear segment translated by `n` times the twist of the singleton member. -/
theorem kpSingletonHeadLift (hExp : KPCuspidalLiftExponentStatement) :
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
    let K := fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let G := fun s => (K s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (G s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    KPProductCalculus hn hA K H c D ε →
    ∀ (S : KPCuspidalSegment.{0, 0} hn hA K H c D ε), S.val.length = 1 →
    ∀ (Δ : Segment.{0, 0} T) (h : S.val.rank = Δ.degree)
      (π₀ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ.degree F)),
      IsSegmentHead T Δ π₀ →
    ∀ ω₀ : Fˣ →* ℂˣ, HasScalarCharacter π₀.representation GeneralLinear.scalar ω₀ →
      (∀ ζ : rootsOfUnity n F, ω₀ ζ = 1) →
      IsKPCharacterLift hn (K S.val.rank) H c (D S.val.rank) ε
        (letI := (D S.val.rank).topology; S.val.base.obj.representation)
        (π₀.representation.comp (GeneralLinear.reindex (finCongr h)).toMonoidHom) →
    ∀ (t : ℝ), S.val.exponent * ((S.val.start : ℝ) + (↑(0 : ℕ) : ℝ)) = t →
    ∀ (π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ.degree F)),
      IsSegmentHead T (Δ.twist ((n : ℝ) * t)) π →
    ∀ (hd : S.val.degree = Δ.degree) (ωt : Subgroup.center (G S.val.degree).Extension →* ℂˣ)
      (L : KPFamilyRep K H c ε D S.val.degree), IsKPSegmentHead hn hA K H c D ε S.val ωt L →
      IsKPCharacterLift hn (K S.val.degree) H c (D S.val.degree) ε
        (letI := (D S.val.degree).topology; L.obj.representation)
        (π.representation.comp (GeneralLinear.reindex (finCongr hd)).toMonoidHom) := by
  intro T K G D ε hcalc S hlen Δ h π₀ hπ₀ ω₀ hω₀ htriv hl t ht π hπ hd ωt L hL
  subst t
  have hm := (hExp F n hζ hn hA H hH c hc ψ hψ D ε S.val.rank S.val.rank_pos S.val.base
    S.property.1.1 S.property.1.2 Δ h π₀ hπ₀ ω₀ hω₀ htriv hl).2 _ π hπ
  have hw := hcalc.isKPWeaklyEquivalent_of_segmentHead_of_length_eq_one S hlen hL
  exact IsKPCharacterLift.of_weak (IsKPCharacterLift.rankCast (L := S.val.member 0)
    (π := π.representation) (S.rank_eq_degree_of_length_eq_one hlen) hd hm) hw

end Langlands.KazhdanPatterson
