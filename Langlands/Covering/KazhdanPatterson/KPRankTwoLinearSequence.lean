import Langlands.Covering.KazhdanPatterson.KPRankTwoLinearSegment
import Langlands.Covering.KazhdanPatterson.KPRankTwoExceptionalLiftComparison
import Langlands.Representation.Classification.JuxtaposedSwapFromLibrary
import Langlands.Representation.Classification.TwoSupercuspidalProductStructureProof

/-! # Exactness of the ordinary rank-two segment sequence -/

namespace Langlands.KazhdanPatterson

open GeneralLinear PadicField.TopologicalData Classification Classification.JuxtaposedShuffle
open _root_.CategoryTheory

/-- The subrepresentation and quotient at the two ends of a reducible representation
with simple proper factors form a short exact sequence. -/
theorem HasSimpleProperFactors.exists_exact {G : Type} [Group G] [TopologicalSpace G]
    {V X Z : SmoothRep.{0,0,0} ℂ G} (h : HasSimpleProperFactors V) (hr : ¬ V.IsIrreducible)
    (hx : IsIrreducibleSocle V.representation X.representation)
    (hz : IsIrreducibleHead V.representation Z.representation) :
    ∃ (j : X.representation.IntertwiningMap V.representation)
      (q : V.representation.IntertwiningMap Z.representation),
      Function.Injective j ∧ Function.Surjective q ∧ Function.Exact j q := by
  obtain ⟨q, hq, _⟩ := hz.2
  obtain ⟨j, hj, hu⟩ := hx.2
  have hk := (h.socle_ker hr hz q hq).1
  have he := hu _ _ hk (SmoothRep.hom (V.subtype q.ker)) (V.subtype_injective q.ker)
  refine ⟨j, q, hj, hq, fun v => ?_⟩
  change q v = 0 ↔ v ∈ j.toLinearMap.range
  rw [← he]
  exact ⟨fun hv => ⟨⟨v, hv⟩, rfl⟩, by rintro ⟨w, rfl⟩; exact w.property⟩

private theorem transport_exact {G : Type} [Group G] [TopologicalSpace G]
    {V X Z : SmoothRep.{0,0,0} ℂ G} {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G W} (e : V.representation.Equiv ρ)
    (h : HasSimpleProperFactors V) (hr : ¬ V.IsIrreducible)
    (hx : IsIrreducibleSocle ρ X.representation) (hz : IsIrreducibleHead ρ Z.representation) :
    ∃ (j : X.representation.IntertwiningMap ρ) (q : ρ.IntertwiningMap Z.representation),
      Function.Injective j ∧ Function.Surjective q ∧ Function.Exact j q := by
  obtain ⟨j, q, hj, hq, he⟩ := h.exists_exact (X := X) (Z := Z) hr (hx.of_equiv e.symm) (hz.of_equiv e.symm)
  refine ⟨e.toIntertwiningMap.comp j, q.comp e.symm.toIntertwiningMap, e.injective.comp hj,
    hq.comp e.symm.surjective, fun w => ?_⟩
  change q (e.symm w) = 0 ↔ ∃ x, e (j x) = w
  rw [he]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (congrArg e hx).trans (e.apply_symm_apply _)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, (e.symm_apply_apply _).symm⟩

section Binary

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) (T : E.TopologicalData)

/-- Zelevinsky's adjacent product theorem for a decreasing segment of two lines. -/
theorem rankTwo_segment_binary :
    letI := T.topology
    ∀ A : SupercuspidalRep.{0,0} (F := E.Carrier) (n := 1),
    ∃ V : SmoothRep.{0,0,0} ℂ (GeneralLinear 2 E.Carrier),
      Nonempty (V ≅ T.segmentInducedDown A.obj 2 Nat.one_pos) ∧
      HasSimpleProperFactors V ∧ ¬ V.IsIrreducible := by
  let := T.topology
  intro A
  let B := SupercuspidalRep.twist (T.determinantPowerCharacter 1 1)
    (T.isOpen_ker_determinantPowerCharacter 1 1)
    (T.ker_determinant_le_ker_determinantPowerCharacter 1 1) A
  let U := BlockShape.uniform 2 1 Nat.one_pos
  let V := (T.normalizedProductInductionFunctor (Shahidi.twoBlocks 1 1 Nat.one_pos Nat.one_pos)).obj
    (twoBlockFactors Nat.one_pos Nat.one_pos B.obj A.obj)
  have hs := (twoSupercuspidalProductStructure E T).2.1 1 Nat.one_pos B A (Or.inr rfl)
  obtain ⟨S, ⟨hs₀, hs₁⟩, _⟩ := hs.2.1
  refine ⟨V, ?_, hs.2.2, fun hi => ?_⟩
  · have hsh : Shahidi.twoBlocks 1 1 Nat.one_pos Nat.one_pos = U :=
      twoBlocks_rankCast_eq_uniform Nat.one_pos
    have he := productFunctor_obj_eq_of_heq (T := T) hsh _ _ (twoBlockFactors_heq Nat.one_pos B.obj A.obj)
    refine ⟨eqToIso he ≪≫ (T.normalizedProductInductionFunctor U).mapIso (Pi.isoMk ?_)⟩
    intro i
    change Fin 2 at i
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0)) i
    · change T.segmentFactor A.obj 1 ≅ T.segmentFactor A.obj ((1 : ℕ) : ℝ)
      rw [Nat.cast_one]
    · change A.obj ≅ T.segmentFactor A.obj ((0 : ℕ) : ℝ)
      rw [Nat.cast_zero]
      exact (segmentFactorZeroIso E T A.obj).symm
  · exact hs₁ ((hi.eq_bot_or_eq_top S).resolve_left hs₀)

end Binary

/-- The two ordinary socles form the principal series sequence, with the subobject
essentially square-integrable. -/
def IsRankTwoSpecialPair {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (χ : Fin 2 → Fˣ →* ℂˣ)
    (X Z : SmoothRep.{0,0,0} ℂ (GeneralLinear 2 F)) : Prop :=
  IsRankTwoLinearSequence χ X Z ∧ JacquetLanglands.IsEssentiallySquareIntegrable X.representation

set_option maxHeartbeats 1500000 in
/-- The ordinary decreasing principal series for adjacent characters has the special
constituent as its subobject and the socle of the reversed induction as quotient. -/
theorem exists_rankTwoSpecialPair {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (χ : Fin 2 → Fˣ →* ℂˣ)
    (ho : ∀ i, IsOpen ((χ i).ker : Set Fˣ)) (hχ : χ 0 = χ 1 * kpAbsoluteValueCharacter F) :
    ∃ X Z, IsRankTwoSpecialPair χ X Z := by
  obtain ⟨X, Z, hx, _, he, hz, hz'⟩ := rankTwo_linear_segment_factors χ ho hχ
  let E := CharZeroLocalField.padicField F
  let T := CharZeroLocalField.topologicalData F
  let := T.topology
  obtain ⟨V, ⟨e⟩, hV, hr⟩ := rankTwo_segment_binary E T (rankTwoLineObject (F := F) χ ho 1)
  obtain ⟨f⟩ := rankTwo_segment_down χ ho hχ
  have h := transport_exact (V := V) (X := X) (Z := Z) ((SmoothRep.equivOfIso e).trans f) hV hr hx hz
  exact ⟨X, Z, ⟨hx, hz', h⟩, he⟩

end Langlands.KazhdanPatterson
