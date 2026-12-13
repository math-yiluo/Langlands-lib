import Langlands.Covering.KazhdanPatterson.OrderOneSegmentPrecedence
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProductProof
import Langlands.Representation.Filtration.LengthTwoMatching
noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory GeneralLinear AllFieldBZ.LocalFieldPackage.TopologicalData
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The packaged carrier of `F` carries the ambient topology. -/
local instance orderOneRealizationTopology : TopologicalSpace (AllFieldBZ.LocalFieldPackage.ofField F).Carrier :=
  (orderOneLinearData F).topology


/-- A presentation of an ordinary segment on a one-fold cover with start zero. -/
structure OrderOneSegmentRealization (hn : ((1 : ℕ) : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity 1 F, a ^ (1 : ℕ) = 1)
    (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity 1 F))
    (H : Fˣ →* Fˣ →* rootsOfUnity 1 F) (c : ℤ)
    (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F))
    (Δ : Segment.{u,u} (orderOneLinearData F)) where
  segment : KPCuspidalSegment.{u,u} hn hA K H c D ε
  start : segment.val.start = 0
  linear : orderOneCuspidalLinear (F := F) segment = Δ

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1000000 in
theorem orderOneFromLinear_supercuspidal {r : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity 1 F))
    (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F))
    (hn : ((1 : ℕ) : F) ≠ 0) (A : SupercuspidalRep.{u,u} (F := F) (n := r)) :
    letI := D.topology
    let Y := (orderOneFromLinear σ D ε).obj A.obj
    Y.obj.IsIrreducible ∧ IsKPQuasicuspidal σ D hn Y.obj.representation := by
  let := D.topology
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let := D.locallyCompactSpace
  let := D.isTopologicalGroup
  let Y := (orderOneFromLinear σ D ε).obj A.obj
  let X := (orderOneToLinear σ D ε).obj Y
  let e := SmoothRep.equivOfIso (orderOneLinearRoundTrip σ D ε A.obj).symm
  have hX : X.IsIrreducible := LengthTwo.isIrreducible_of_equiv e A.property.1
  refine ⟨(orderOneToLinear_isIrreducible_iff σ D ε Y).mp hX, ?_⟩
  have hq : IsSupercuspidal X.representation := isSupercuspidal_of_equiv e A.property.2
  intro B hB
  let C := kpParabolicTriple σ D hn B
  let q := (Jacquet.Localization.trivialEquiv Y.obj.representation C.U C.M C.normalizes).toLinearEquiv
  let j := ((orderOneParabolicFunctors.{u,u} F r σ D ε B).2.some).app Y
  let f := (SmoothRep.equivOfIso j).toLinearEquiv
  have := ((GeneralLinear.isSupercuspidal_iff_standard _).mp hq).2 B hB
  let hJ : Subsingleton ((kpNormalizedJacquet σ D hn ε B ⋙ orderOneLeviToLinear σ D B ε).obj Y).obj :=
    (f.trans (B.jacquetModuleEquiv X.representation)).injective.subsingleton
  let hL : Subsingleton (Jacquet.Localization.Coinvariants Y.obj.representation C.U 1) := hJ
  exact q.symm.injective.subsingleton

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1200000 in
theorem OrderOneSegmentRealization.nonempty
    (hζ : (primitiveRoots 1 F).Nonempty) (hn : ((1 : ℕ) : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity 1 F, a ^ (1 : ℕ) = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity 1 F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (c : ℤ)
    (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity 1 F)
    (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
    (D : ∀ s, LocalSplitData (projection
      ((steinbergKPCocycle (hc s) (ψ s) 1 hn hA H 0).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F))
    (Δ : Segment.{u,u} (orderOneLinearData F)) :
    Nonempty (OrderOneSegmentRealization hn hA
      (fun s => steinbergKPCocycle (hc s) (ψ s) 1 hn hA H 0) H c D ε Δ) := by
  let K := fun s => steinbergKPCocycle (hc s) (ψ s) 1 hn hA H 0
  let σ := fun s => (K s).pointwiseMul (determinantTwist H c)
  rcases Δ with ⟨⟨r, hr, cls⟩, l, hl⟩
  obtain ⟨A, rfl⟩ := Quotient.exists_rep cls
  let Y := (orderOneFromLinear (σ r) (D r) ε).obj A.obj
  obtain ⟨hi, hq⟩ := orderOneFromLinear_supercuspidal (σ r) (D r) ε hn A
  have hex : ∃ t, IsKPReducibilityExponent hn hA K H c D ε hr Y t :=
    (kpTwoCuspidalProduct F 1 hζ hn hA H hH c hc ψ hψ D ε).2.2 r hr Y hi hq
  obtain ⟨t, ht⟩ := hex
  let δ : KPCuspidalSegment.{u,u} hn hA K H c D ε :=
    ⟨⟨r, hr, Y, t, 0, l, hl⟩, ⟨hi, hq⟩, ht⟩
  refine ⟨δ, rfl, ?_⟩
  let b : CuspidalDatum.{u,u} (orderOneLinearData F) :=
    ⟨r, hr, (orderOneCuspidalBase (F := F) δ).isoClass⟩
  have he : (orderOneCuspidalBase (F := F) δ).isoClass = A.isoClass := by
    apply (SupercuspidalRep.isoClass_eq_iff _ _).mpr
    exact ⟨ObjectProperty.isoMk _ (orderOneLinearRoundTrip (σ r) (D r) ε A.obj)⟩
  change (⟨b.twist ((0 : ℤ) : ℝ), l, hl⟩ : Segment.{u,u} (orderOneLinearData F)) = _
  rw [Int.cast_zero, CuspidalDatum.twist_zero]
  unfold b
  rw [he]
  rfl

end Langlands.KazhdanPatterson
