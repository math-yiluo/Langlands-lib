import Langlands.Correspondence.Laumon.CoverCompletionInvariants
import Langlands.Correspondence.Laumon.CoverCompletionEmbedding
import Langlands.Correspondence.Laumon.PointCompletionChoiceExistence
import Langlands.Correspondence.Laumon.CurveDifferentialsStalk
import Langlands.CommutativeAlgebra.DVRCompletionInvariants

/-! # Local invariants of the completion of a finite cover -/

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing ValuativeRel
open Langlands.ClassFieldTheory.Local Langlands.CommutativeAlgebra
open scoped Langlands.ClassFieldTheory.Local

namespace Langlands.Henniart.Laumon

universe u

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel curveStalkAlgebra
  curveStalkFunctionFieldAlgebra isLocalHom_curveStalkAlgebra isScalarTower_curveStalkAlgebra

set_option synthInstance.maxHeartbeats 400000 in
private theorem dense_base_of_curve {k : Type u} [Field k] [Finite k]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsIntegral X.left] {x : X.left} (hx : x ∈ X.left.finitePoints)
    (cx : PointCompletionChoice X.left x) :
    DenseRange cx.baseEmbedding := by
  have : IsDedekindDomain Γ(X.left, cx.W) :=
    isDedekindDomain_of_smoothOfRelativeDimension_one X cx.isAffineOpen
  refine cx.denseRange_baseEmbedding
    (primeIdealOf_ne_bot_of_smoothOfRelativeDimension_one X hx cx.isAffineOpen cx.mem) hx ?_
  have : Nonempty (⊤ : X.left.Opens) := ⟨⟨x, trivial⟩⟩
  let g : k →+* X.left.functionField := (X.left.germToFunctionField ⊤).hom.comp
    (X.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
  have := charP_of_injective_ringHom g.injective (ringChar k)
  rw [ringChar.eq X.left.functionField (ringChar k)]
  exact CharP.ringChar_ne_zero_of_finite k

private theorem card_residueField_eq_pow_degree {k : Type u} [Field k] [Finite k]
    {C : Scheme.{u}} (p : C ⟶ Spec (.of k)) {z : C} (hz : z ∈ C.finitePoints) :
    Nat.card (C.residueField z) = Nat.card k ^ p.degreeOver z := by
  let : Algebra k (C.residueField z) := (p.residueFieldAlgebraMap z).toAlgebra
  have : Finite (C.residueField z) := C.mem_finitePoints.mp hz
  exact Module.natCard_eq_pow_finrank

set_option synthInstance.maxHeartbeats 400000 in
private theorem map_maximalIdeal_eq_pow_curvePrime {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X)
    (hgen : f (genericPoint Y) = genericPoint X) (y : Y)
    [IsDiscreteValuationRing (X.presheaf.stalk (f y))]
    [IsDiscreteValuationRing (Y.presheaf.stalk y)]
    [IsDedekindDomain (curveSemilocalRing f y)]
    [Algebra.IsAlgebraic (X.presheaf.stalk (f y)) Y.functionField] :
    (maximalIdeal (X.presheaf.stalk (f y))).map
      (algebraMap (X.presheaf.stalk (f y)) (Y.presheaf.stalk y)) =
      maximalIdeal (Y.presheaf.stalk y) ^
        (curvePrime f y).ramificationIdx (X.presheaf.stalk (f y)) := by
  let A := X.presheaf.stalk (f y)
  let B := Y.presheaf.stalk y
  obtain ⟨t, ht⟩ := (IsPrincipalIdealRing.principal (maximalIdeal A)).principal
  have hval := IntegralClosureDvrCenter.ramificationIdx_centerIdeal (O := B)
    (IsDiscreteValuationRing.not_a_field A) (algebraMap_stalk_functionField_injective f hgen y)
    t ht
  change ((curvePrime f y).ramificationIdx A : ℕ∞) =
    IsDiscreteValuationRing.addVal B (algebraMap A B t) at hval
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  change Ideal.map (algebraMap A B) (maximalIdeal A) =
    maximalIdeal B ^ (curvePrime f y).ramificationIdx A
  rw [ht, Ideal.map_span, Set.image_singleton, hπ.maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton]
  exact (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mp
    (hval.symm.trans (hπ.addVal_pow _).symm)

section LocalDifferent

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

private theorem local_different_eq_pow_length {F E : Type*}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (hcont : Continuous (algebraMap F E)) :
    ∃ n : ℕ, differentIdeal (𝒪[F]) (𝒪[E]) = 𝓂[E] ^ n ∧
      Module.length (𝒪[E]) Ω[(𝒪[E])⁄(𝒪[F])] = n := by
  have : IsFractionRing (𝒪[F]) F := (Valuation.integer.integers (valuation F)).isFractionRing
  have : IsFractionRing (𝒪[E]) E := (Valuation.integer.integers (valuation E)).isFractionRing
  have : Module.Finite (𝒪[F]) (𝒪[E]) := localIntegerAlgebra_finite F E hcont
  have : Algebra.IsSeparable (FractionRing (𝒪[F])) (FractionRing (𝒪[E])) :=
    TameDifferent.isSeparable_fractionRing (𝒪[F]) F E
  have : Algebra.IsSeparable ((𝒪[F]) ⧸ 𝓂[F]) ((𝒪[E]) ⧸ 𝓂[E]) :=
    inferInstanceAs (Algebra.IsSeparable (ResidueField (𝒪[F])) (ResidueField (𝒪[E])))
  exact DVRCompletionInvariants.differentIdeal_eq_pow_length (𝒪[F]) (𝒪[E])

end LocalDifferent

private theorem compare_different {A B K L F E : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Field K] [Algebra A K] [Field L] [Algebra B L]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (hcont : Continuous (algebraMap F E))
    (i : K →+* F) (hi : ((valuation F).comap i).Integers A)
    (j : L →+* E) (hj : ((valuation E).comap j).Integers B)
    (hcomm : ∀ a : A, algebraMap (𝒪[F]) (𝒪[E]) (ValuationCompletion.integersMap i hi a) =
      ValuationCompletion.integersMap j hj (algebraMap A B a))
    (hdi : DenseRange i) (hdj : DenseRange j)
    (hinj : Function.Injective (algebraMap A B))
    {δ : ℕ} (hlenB : Module.length B Ω[B⁄A] = δ) :
    differentIdeal (𝒪[F]) (𝒪[E]) = 𝓂[E] ^ δ := by
  obtain ⟨n, hn, hlenW⟩ := local_different_eq_pow_length (F := F) (E := E) hcont
  have hlen := DVRCompletionInvariants.length_kaehler_eq i hi j hj hcomm hdi hdj hinj
    (fun h => ENat.natCast_ne_top δ (hlenB.symm.trans h))
    (fun h => ENat.natCast_ne_top n (hlenW.symm.trans h))
  have he := ENat.natCast_inj.mp (hlenW.symm.trans (hlen.symm.trans hlenB))
  exact hn.trans (congrArg (𝓂[E] ^ ·) he)

set_option maxHeartbeats 5500000 in
set_option synthInstance.maxHeartbeats 550000 in
/-- The completion at the selected point preserves the ramification index, residue degree,
and different exponent of a finite separable cover of smooth curves. -/
theorem coverCompletionInvariants : CoverCompletionInvariantsStatement.{u} := by
  intro k _ _ X Y _ _ _ _ _ _ _ _ _ _ f _ hgen hsep τ hτ x cx s y hxy c hv
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  let : Y.left.Over (Spec (.of k)) := ⟨Y.hom⟩
  have : SmoothOfRelativeDimension 1 (X.left ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 X.hom)
  have : SmoothOfRelativeDimension 1 (Y.left ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 Y.hom)
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  let : Algebra X.left.functionField Y.left.functionField := (f.left.functionFieldMap hgen).hom.toAlgebra
  have : FiniteDimensional X.left.functionField Y.left.functionField :=
    f.left.finiteDimensional_functionField hgen
  rcases x with ⟨x, hx⟩
  change f.left y.1 = x at hxy
  subst x
  let A := X.left.presheaf.stalk (f.left y.1)
  let B := Y.left.presheaf.stalk y.1
  let F := LaurentSeries cx.datum.κ
  let E := pointCoverCompletionField cx τ s
  have : FiniteDimensional F E := finiteDimensional_pointCoverCompletionField cx τ hτ s
  let S := Langlands.Ramification.Local.localTopologicalData F E
  let := S.topology
  let := S.valuativeRel
  have := S.valuativeExtension
  have := S.localField
  have := S.moduleTopology
  let V := (valuation F).integer
  let W := (valuation E).integer
  let i := cx.baseEmbedding
  let j := coverCompletionEmbedding cx τ s
  have hy : IsClosed ({y.1} : Set Y.left) :=
    (Set.ext_iff.mp Y.hom.finitePoints_eq_closedPoints y.1).mp y.2
  have : IsDiscreteValuationRing A := isDiscreteValuationRing_stalk_apply k f.left y.1 hy
  have : IsDiscreteValuationRing B := isDiscreteValuationRing_stalk k hy
  have hdi : DenseRange i := dense_base_of_curve X hx cx
  have hcont : Continuous (algebraMap F E) :=
    (continuous_id.smul continuous_const).congr fun a => (Algebra.algebraMap_eq_smul_one a).symm
  have hdj : DenseRange j := denseRange_coverCompletionEmbedding cx τ s hτ hdi hcont
  have hi : ((valuation F).comap i).Integers A :=
    ValuationCompletion.integers_of_center i _ cx.baseEmbedding_center
  have hcy := ValuationCompletion.integers_of_center c.baseEmbedding _ c.baseEmbedding_center
  have hle (b : Y.left.functionField) :
      valuation E (j b) ≤ 1 ↔ valuation (LaurentSeries c.datum.κ) (c.baseEmbedding b) ≤ 1 :=
    (valuation_coverCompletionEmbedding_le_one_iff cx τ s b).trans
      ((hv _).trans (c.sepValuation_algebraMap_le_one_iff b))
  have hj : ((valuation E).comap j).Integers B :=
    ⟨hcy.hom_inj, fun b => (hle _).mpr (hcy.map_le_one b),
      fun {b} hb => hcy.exists_of_le_one ((hle b).mp hb)⟩
  have hfmap (a : A) : algebraMap X.left.functionField Y.left.functionField
      (algebraMap A X.left.functionField a) =
        algebraMap B Y.left.functionField (algebraMap A B a) :=
    functionFieldMap_algebraMap f.left hgen y.1 a
  have hcomm (a : A) : algebraMap V W (ValuationCompletion.integersMap i hi a) =
      ValuationCompletion.integersMap j hj (algebraMap A B a) := by
    apply Subtype.ext
    change algebraMap F E (i (algebraMap A X.left.functionField a)) =
      j (algebraMap B Y.left.functionField (algebraMap A B a))
    exact (coverCompletionEmbedding_algebraMap cx τ s hτ _).symm.trans (congrArg j (hfmap a))
  change (localRamificationFactor F E : ℤ) = f.left.ramificationIndex y.1 ∧
    localResidueDegree F E * X.hom.degreeOver (f.left y.1) = Y.hom.degreeOver y.1 ∧
    differentIdeal V W = maximalIdeal W ^ curveDifferentExponent f.left y.1
  refine ⟨?_, ?_, ?_⟩
  · have := isDedekindDomain_curveSemilocalRing k f.left hgen hsep y.1
    have := isAlgebraic_stalk_functionField f.left hgen y.1
    have hr := DVRCompletionInvariants.ramification_eq i hi j hj hcomm hdi hdj
      (map_maximalIdeal_eq_pow_curvePrime f.left hgen y.1)
      (map_maximalIdeal_eq_localRamificationFactor F E)
    exact (congrArg Int.ofNat hr.symm).trans
      (ramificationIndex_eq_ramificationIdx k f.left hgen hsep y.1 hy).symm
  · have cardV : Nat.card (ResidueField V) = Nat.card k ^ X.hom.degreeOver (f.left y.1) :=
      (Nat.card_congr (DVRCompletionInvariants.residueEquiv i hi hdi).symm.toEquiv).trans
        (card_residueField_eq_pow_degree X.hom hx)
    have cardW : Nat.card (ResidueField W) = Nat.card k ^ Y.hom.degreeOver y.1 :=
      (Nat.card_congr (DVRCompletionInvariants.residueEquiv j hj hdj).symm.toEquiv).trans
        (card_residueField_eq_pow_degree Y.hom y.2)
    have hcard := localResidue_card F E
    change Nat.card (ResidueField W) = Nat.card (ResidueField V) ^ localResidueDegree F E at hcard
    rw [cardV, cardW, ← pow_mul, Nat.mul_comm (X.hom.degreeOver (f.left y.1))] at hcard
    exact (pow_right_strictMono₀ (Finite.one_lt_card (α := k))).injective hcard.symm
  · have hlenB : Module.length B Ω[B⁄A] = curveDifferentExponent f.left y.1 := by
      let : Algebra k A := stalkAlgebraOver k X.left (f.left y.1)
      let : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
      have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have h := stalkDifferentialsCokernelLength_eq k f.left hgen hsep y.1 hy
      exact (KaehlerMapBaseChange.length_quot_range_mapBaseChange k A B).symm.trans h
    have : Algebra.IsSeparable F E := IntermediateField.isSeparable_tower_bot F E
    have hinj : Function.Injective (algebraMap A B) := by
      intro a b hab
      apply IsFractionRing.injective A X.left.functionField
      apply (algebraMap X.left.functionField Y.left.functionField).injective
      exact (hfmap a).trans ((congrArg (algebraMap B Y.left.functionField) hab).trans (hfmap b).symm)
    exact compare_different (A := A) (B := B) (F := F) (E := E) hcont i hi j hj hcomm
      hdi hdj hinj hlenB

end Langlands.Henniart.Laumon
