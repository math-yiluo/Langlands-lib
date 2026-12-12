import Langlands.BaseChange.Unitary.SimilitudeGlobalComparison
import Langlands.BaseChange.Unitary.SimilitudeElementarySupport
import Langlands.BaseChange.Unitary.CompletedSimilitudeTorusCharts
import Langlands.BaseChange.RegularElementaryDoubleCoset
import Langlands.Group.GL.BorelParabolicOrbits
import Langlands.Representation.Exponents.ArbitraryParabolicLeviPoints

/-! # Common levels for hyperspecial elementary tests -/

noncomputable section

set_option autoImplicit false

open Langlands.GeneralLinear Langlands.GeneralLinear.BruhatNormalForm Langlands.Hecke
  Langlands.Jacquet Langlands.LocalField Langlands.Shimura Topology
open Langlands.Aubert.General.RepresentedParabolic (subgroupCongrContinuous)
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (E : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

omit [NeZero n] in
private theorem standardLevi_eq_torus_of_blocks {S : Type*} [CommRing S] [TopologicalSpace S]
    [IsTopologicalRing S]
    [T2Space S] (C : SimilitudeModel S n) (P : StandardLeviShape C.unitary)
    (h : ∀ w i j, (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j → i = j) :
    C.standardLevi P = C.T := by
  refine le_antisymm ?_ (C.torus_le_standardLevi P)
  intro g hg
  apply (C.mem_T_iff g).2
  intro i j hij
  funext w
  exact (C.mem_standardLevi_iff_offBlock_eq_zero P g).1 hg w i j (fun he => hij (h w i j he))

variable {E}

/-- The strict weights give the singleton block shape in every lower component. -/
theorem SimilitudeElementaryParameter.base_blocks_eq_singletons
    (p : SimilitudeElementaryParameter E) (hp : p.IsRegular) (w : E.base.unitary.W) :
    p.base.shape.blocks w = BlockShape.singletons n := by
  by_contra hb
  obtain ⟨i, j, hij, he⟩ :=
    BorelParabolicOrbits.exists_lt_blockIndex_eq_of_ne_singletons hb
  exact (hp w hij).ne ((p.base.weight_eq_iff w i j).2 he).symm

/-- The upper blocks coincide with the corresponding lower blocks. -/
theorem SimilitudeElementaryParameter.upper_blocks_eq_singletons
    (p : SimilitudeElementaryParameter E) (hp : p.IsRegular) (w : E.upper.unitary.W) :
    p.upper.shape.blocks w = BlockShape.singletons n :=
  (p.blocks_eq w).trans (p.base_blocks_eq_singletons hp (E.componentSource w))

/-- The upper weights are strict as well. -/
theorem SimilitudeElementaryParameter.upper_weight_strictAnti (p : SimilitudeElementaryParameter E)
    (hp : p.IsRegular) (w : E.upper.unitary.W) : StrictAnti (p.upper.weight w) := by
  intro i j hij
  refine (p.upper.positive w hij.le).lt_of_ne fun he => ?_
  have hb := (p.upper.weight_eq_iff w j i).1 he
  rw [p.blocks_eq w] at hb
  exact (hp (E.componentSource w) hij).ne ((p.base.weight_eq_iff _ _ _).2 hb)

/-- At a strict parameter the lower and upper standard Levis are diagonal. -/
theorem SimilitudeElementaryParameter.levi_eq_torus (p : SimilitudeElementaryParameter E)
    (hp : p.IsRegular) : p.leviF = E.base.T ∧ p.leviL = E.upper.T := by
  have h (w : E.base.unitary.W) (i j : Fin n)
      (he : (p.base.shape.blocks w).coordinateBlock i = (p.base.shape.blocks w).coordinateBlock j) :
      i = j :=
    (hp w).injective ((p.base.weight_eq_iff w i j).2 he)
  refine ⟨standardLevi_eq_torus_of_blocks E.base _ h,
    standardLevi_eq_torus_of_blocks E.upper _ ?_⟩
  intro w i j he
  rw [p.blocks_eq w] at he
  exact h (E.componentSource w) i j he

private theorem standardRadicals_eq_borel_of_blocks {S : Type*} [CommRing S] [TopologicalSpace S]
    {n : ℕ} (C : SimilitudeModel S n) (P : StandardLeviShape C.unitary)
    (h : ∀ w, P.blocks w = BlockShape.singletons n) :
    C.standardRadical P = C.N ∧ C.standardOppositeRadical P = C.oppositeRadical := by
  constructor
  · ext g
    rw [C.mem_N_iff_toPi_mem_piUpper]
    change (C.toPi g ∈ Subgroup.pi Set.univ (fun w => (P.blocks w).unipotentSubgroup _)) ↔ _
    simp only [h, BlockShape.singletons_unipotentSubgroup, piUpper]
  · ext g
    rw [C.mem_oppositeRadical_iff_toPi]
    change (C.toPi g ∈ Subgroup.pi Set.univ (fun w => (P.blocks w).oppositeUnipotentSubgroup _)) ↔ _
    simp only [h, SimilitudeModel.singleton_opposite_eq_lower, piLower]

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

section PositiveRank

variable {d : ℕ} {D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F (d + 1)}

/-- Diagonal congruence gives an Iwahori subgroup at each strict parameter. -/
theorem SimilitudeElementaryParameter.hyperspecial_iwahori
    (p : SimilitudeElementaryParameter D) (hp : p.IsRegular) :
    HasElementaryIwahori D.base.K (D.base.standardRadical p.base.shape) p.leviF
      (D.base.standardOppositeRadical p.base.shape) p.base.t.val ∧
    HasElementaryIwahori D.upper.K (D.upper.standardRadical p.upper.shape) p.leviL
      (D.upper.standardOppositeRadical p.upper.shape) p.upper.t.val := by
  obtain ⟨hl, hlu⟩ := standardRadicals_eq_borel_of_blocks D.base p.base.shape
    (p.base_blocks_eq_singletons hp)
  obtain ⟨hu, huu⟩ := standardRadicals_eq_borel_of_blocks D.upper p.upper.shape
    (p.upper_blocks_eq_singletons hp)
  obtain ⟨htF, htL⟩ := p.levi_eq_torus hp
  rw [hl, hlu, hu, huu, htF, htL]
  exact ⟨D.base.hasElementaryIwahori_diagonal p.base p.base_scalar_lt_one hp,
    D.upper.hasElementaryIwahori_diagonal p.upper p.upper_scalar_lt_one
      (p.upper_weight_strictAnti hp)⟩

private theorem elementarySupport_at_firstPrincipal {S : Type*} [CommRing S] [TopologicalSpace S]
    [IsTopologicalRing S] [T2Space S] (C : SimilitudeModel S (d + 1)) {π : Sˣ}
    (p : C.PositiveElementaryParameter π) (σ : MulAut C.G)
    (H : StrictIwahoriFiltration C.diagonalCongruence C.N C.T C.oppositeRadical p.t.val σ)
    (hσ : Continuous σ) (hK : ∀ k ∈ C.K.subgroup, σ k ∈ C.K.subgroup)
    (M : Subgroup C.G) (hM : M = C.T) (hc : IsClosed (M : Set C.G)) :
    ∃ ho : IsOpen (elementarySupport C.K M p.t.val σ),
      elementaryTest C.K M p.t.val σ C.normalizedHaar hc hσ ho ∈
        TestFunction.biInvariant C.firstPrincipalLevel.subgroup C.firstPrincipalLevel.subgroup := by
  subst M
  let ho := C.isOpen_elementarySupport_of_filtration p σ H hσ
  exact ⟨ho, C.elementaryTest_mem_biInvariant_of_filtration p σ H hσ hK ho⟩

/-- The hyperspecial elementary functions have open supports and are
bi-invariant under the first principal congruence subgroups. -/
theorem SimilitudeElementaryParameter.hyperspecial_support_and_biInvariant
    (p : SimilitudeElementaryParameter D) (hp : p.IsRegular) :
    ∃ (hoF : IsOpen (elementarySupport D.base.K p.leviF p.base.t.val 1))
      (hoL : IsOpen (elementarySupport D.upper.K p.leviL p.upper.t.val D.action)),
      elementaryFunction p D.base.K hoF ∈
        TestFunction.biInvariant D.base.firstPrincipalLevel.subgroup D.base.firstPrincipalLevel.subgroup ∧
      twistedElementaryFunction p D.upper.K D.continuous_action hoL ∈
        TestFunction.biInvariant D.upper.firstPrincipalLevel.subgroup D.upper.firstPrincipalLevel.subgroup := by
  let HF := D.base.elementaryStrictFiltration p.base p.base_scalar_lt_one hp 1
    (fun _ _ => Iff.rfl) (fun _ => Iff.rfl)
  let HL := D.upper.elementaryStrictFiltration p.upper p.upper_scalar_lt_one
    (p.upper_weight_strictAnti hp) D.action (fun j x => by
      cases j with
      | zero => exact D.action_mem_diagonalCongruence_iff x
      | succ j => exact D.action_mem_principalLevel_iff (j + 1) x)
    D.action_mem_oppositeRadical_iff
  obtain ⟨htF, htL⟩ := p.levi_eq_torus hp
  obtain ⟨hoF, hbF⟩ := elementarySupport_at_firstPrincipal D.base p.base 1 HF
    (by change Continuous (id : D.base.G → D.base.G); exact continuous_id)
    (fun _ h => h) p.leviF htF (D.base.isClosed_standardLevi p.base.shape)
  obtain ⟨hoL, hbL⟩ := elementarySupport_at_firstPrincipal D.upper p.upper D.action HL
    D.continuous_action D.action_mem_K p.leviL htL (D.upper.isClosed_standardLevi p.upper.shape)
  exact ⟨hoF, hoL, hbF, hbL⟩

/-- The cyclic generator preserves the upper first principal congruence subgroup. -/
theorem UnramifiedSimilitudeDatum.action_map_firstPrincipalLevel
    (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F (d + 1)) :
    D.upper.firstPrincipalLevel.subgroup.map D.action.toMonoidHom =
      D.upper.firstPrincipalLevel.subgroup := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (D.action_mem_principalLevel_iff 1 y).2 hy
  · intro hx
    have h : D.action (D.action.symm x) ∈ D.upper.productPrincipalLevel 1 := by
      rwa [D.action.apply_symm_apply]
    exact ⟨D.action.symm x, (D.action_mem_principalLevel_iff 1 _).1 h, D.action.apply_symm_apply x⟩

end PositiveRank

section CompletedLevel

variable [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]
  (P : CompletedUnramifiedFieldChart F F)
  (Q : CompletedQuadraticCoefficientChart E.base P)
  (A : CompletedScalarCycle E.extension E.generator E.degree)

local notation "Kc" => FractionRing (Integers F)
local notation "ι" => Fin (A.cycle.lengthPred + 1)
local notation "T" => (Fin n → Kcˣ) × Kcˣ
local notation "V" => Q.completedLevel E P A

private local instance : TopologicalSpace Kc := frobeniusCompletionTopology F
private local instance : ValuativeRel Kc := frobeniusCompletionValuativeRel F
private local instance : IsValuativeTopology Kc := frobeniusCompletion_isValuativeTopology F

set_option maxHeartbeats 2500000 in
/-- The hyperspecial Levi levels have the completed arithmetic fixed-point presentation. -/
def SimilitudeElementaryParameter.hyperspecialLeviLevel
    (p : SimilitudeElementaryParameter E) (hp : p.IsRegular) :
    ElementaryLeviLevel.{u, v, z, w, a, b, r, r, r, r} (A := ι → T) p E.base.K E.upper.K := by
  let eF := subgroupCongrContinuous (p.levi_eq_torus hp).1
  let eL := subgroupCongrContinuous (p.levi_eq_torus hp).2
  let fixedF : p.leviF ≃ₜ* (V).G := eF.trans (Q.baseTorusEquiv E P A)
  let fixedL : p.leviL ≃ₜ* (V).GE := eL.trans (Q.upperTorusEquiv E P A)
  have hf (m : p.leviF) : (fixedF m : ι → T) = Q.evalBaseTorus E P A (eF m) := rfl
  have hl (m : p.leviL) :
      (fixedL m : ι → T) = (Q.upperEvaluations E P A).evalTorus (eL m) := rfl
  refine {
    level := V
    degree_eq := rfl
    continuous_frobenius := continuous_completedTorusLevel_frobenius F
      A.cycle.fieldDegree E.degree A.cycle.degree_eq A.cycle.cyclic.pos Q.exchanges
    twist := Q.completedTwist E P A
    fixedF := fixedF
    fixedL := fixedL
    extend := ?_
    action := ?_
    base_level := ?_
    upper_level := ?_
    coefficientField := fun _ => Kc
    coefficientMap := Q.completedCoefficientMap E P A
    matrixChart := fun w => Q.completedMatrixChart E P A w (p.upper.shape.blocks w)
    matrix_fixed := ?_
    multiplierRing := ι → Kc
    multiplierMap := RingHom.pi A.coordinate
    multiplierMap_injective := A.isEmbedding_coordinates.injective
    multiplierChart := CompletedQuadraticCoefficientChart.completedMultiplierChart E A
    multiplier_fixed := ?_ }
  · intro m
    obtain ⟨x, hx, he⟩ := Q.evalTorus_baseChange E P A (eF m)
    refine ⟨eL.symm x, hx, Subtype.ext ?_⟩
    change (fixedL (eL.symm x) : ι → T) = (fixedF m : ι → T)
    rwa [hl, hf, ContinuousMulEquiv.apply_symm_apply]
  · intro m
    obtain ⟨x, hx, he⟩ := Q.evalTorus_action E P A (eL m)
    refine ⟨eL.symm x, hx, Subtype.ext ?_⟩
    change (fixedL (eL.symm x) : ι → T) =
      (Q.torusShift E P A ^ (A.power : ℤ)) (fixedL m : ι → T)
    rwa [hl, hl, ContinuousMulEquiv.apply_symm_apply, zpow_natCast]
  · apply Subgroup.ext
    intro m
    change (fixedF m : ι → T) ∈ (V).KL ↔ m.val ∈ E.base.K.subgroup
    rw [hf]
    exact Q.evalBaseTorus_mem_integral_iff E P A (eF m)
  · apply Subgroup.ext
    intro m
    change (fixedL m : ι → T) ∈ (V).KL ↔ m.val ∈ E.upper.K.subgroup
    rw [hl]
    exact Q.evalUpperTorus_mem_integral_iff E P A (eL m)
  · intro m w
    change (Q.completedMatrixChart E P A w (p.upper.shape.blocks w) (fixedL m : ι → T)).val = _
    rw [hl]
    exact Q.completedMatrixChart_evalTorus E P A (eL m) w _
  · intro m
    change CompletedQuadraticCoefficientChart.completedMultiplierChart E A (fixedL m : ι → T) = _
    rw [hl]
    exact Q.completedMultiplierChart_evalTorus E P A (eL m)

end CompletedLevel

section FixedLevels

variable {k : Type} [Field k] [CharZero k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {rank : ℕ} [NeZero rank]
  (D₀ : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} k rank)

set_option maxHeartbeats 1000000 in
/-- The elementary matching input gives hyperspecial tests with two common
first principal congruence levels, independent of the regular parameter. -/
theorem similitudeHyperspecialElementaryMatchingAtFixedLevels :
    SimilitudeHyperspecialElementaryMatchingAtFixedLevels D₀ := by
  intro hmatch
  obtain ⟨P⟩ := CompletedUnramifiedFieldChart.nonempty_base (F := k)
  let := P.embedding.isDomain
  let := P.embedding.isDVR
  let := frobeniusCompletionTopology k
  let := frobeniusCompletionValuativeRel k
  let := frobeniusCompletion_isValuativeTopology k
  obtain ⟨Q⟩ := CompletedQuadraticCoefficientChart.nonempty D₀.base P D₀.quadratic
  obtain ⟨A⟩ := CompletedScalarCycle.nonempty D₀.extension D₀.generator D₀.degree D₀.cyclic
  cases rank with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d =>
    refine ⟨D₀.base.firstPrincipalLevel, D₀.upper.firstPrincipalLevel, D₀.continuous_action,
      D₀.base.principalLevel_one_le_diagonalCongruence.trans D₀.base.diagonalCongruence_le_K,
      D₀.upper.principalLevel_one_le_diagonalCongruence.trans D₀.upper.diagonalCongruence_le_K,
      D₀.action_map_firstPrincipalLevel, ?_⟩
    intro p hp
    obtain ⟨hoF, hoL, hbF, hbL⟩ := p.hyperspecial_support_and_biInvariant hp
    obtain ⟨hIF, hIL⟩ := p.hyperspecial_iwahori hp
    let L := p.hyperspecialLeviLevel P Q A hp
    exact ⟨hoF, hoL, hbF, hbL,
      hmatch p D₀.base.K D₀.upper.K _ L hIF hIL D₀.continuous_action hoF hoL⟩

end FixedLevels

end Langlands.BaseChange.Unitary
