import Langlands.Endoscopy.CoTempered.ComponentCoefficient
import Langlands.Endoscopy.CoTempered.ComponentStages
import Langlands.Representation.Parabolic.LeviInflationAdmissibilityProof

/-! # Explicit longest pieces for the twisted Euler calculation -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
namespace Langlands.Endoscopy.CoTempered.ComponentEuler
open Langlands.Aubert.Twisted Langlands.Aubert.General Langlands.Group.RelativeWeylIndexing
open Langlands.Endoscopy.Classification Induction BaseChange MeasureTheory HarmonicAnalysis Classical
universe g g' r r' i i' u w v

namespace InductionChart
section Section
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K : OpenSubgroup G} (D : IndexTwo K.toSubgroup)
    {M : Subgroup G} (R : IndexTwo.Parabolic K M) (hε : D.ε ∈ M)
    (hc : IsClosed (R.P.subgroupOf K.toSubgroup : Set K.toSubgroup))
    (hk : CompactSpace (LeftQuotient (R.P.subgroupOf K.toSubgroup)))
    (hp : Continuous R.dec.projection)

/-- Inclusion of the connected Levi splits the restricted projection. -/
def parabolicSplitting : (ofParabolic D R hε hc hk hp).Splitting where
  j :=
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩, R.dec.levi_le x.val.property⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  continuous := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  section_eq m := Subtype.ext (R.dec.projection_levi m.val)

end Section

section Models
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {D : IndexTwo K}
    {G' : Type g'} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    {K' : Subgroup G'} {D' : IndexTwo K'} (I : InductionChart D D') (S : I.Splitting)
    {H : Subgroup K'} {X : Type r} [AddCommGroup X] [Module ℂ X]
    {ξ : Representation ℂ H X} (A : ECR.TwistedExtension D'.conjugation (smoothInduced H ξ))

include S in
private theorem direct_admissible (h : IsAdmissible (smoothInduced H ξ)) :
    IsAdmissible (smoothInduced (I.refinement H) (I.directCoefficient H ξ)) := by
  let := I.compact
  apply isAdmissible_of_equiv (I.flatten H S ξ)
  apply smoothInduced_isAdmissible_of_compactSpace
  exact (isAdmissible_comp_iff_of_open_surjective _ I.p I.continuous I.isOpenMap
    (fun x => ⟨S.j x, S.section_eq x⟩)).mpr ((isAdmissible_twist_iff I.χ _ I.smooth).mpr h)

local notation "E" => I.flatten H S ξ

/-- The outside action on the single induced function space of the refinement. -/
def directOperator : Module.End ℂ (SmoothFunctions (I.refinement H) (I.directCoefficient H ξ)) :=
  (E).toLinearEquiv.toLinearMap ∘ₗ I.operator A ∘ₗ (E).symm.toLinearEquiv.toLinearMap

theorem directOperator_eval (B : Module.End ℂ X)
    (hB : ∀ f, eval H ξ (A.op f) 1 = B (eval H ξ f 1))
    (f : SmoothFunctions (I.refinement H) (I.directCoefficient H ξ)) (x : K) :
    eval (I.refinement H) _ (I.directOperator S A f) x =
      B (eval (I.refinement H) _ f (D.conjugation x)) := by
  let y := (E).symm f
  have hy : E y = f := (E).apply_symm_apply f
  refine (I.flatten_eval H S ξ (I.operator A y) x).trans ?_
  refine (hB (eval I.P _ y (D.conjugation x))).trans (congrArg B ?_)
  exact (I.flatten_eval H S ξ y (D.conjugation x)).symm.trans
    (congrArg (fun w => eval (I.refinement H) (I.directCoefficient H ξ) w (D.conjugation x)) hy)

/-- A fixed piece on the direct function space. -/
def directPiece (h : IsAdmissible (smoothInduced H ξ)) : Piece.{g,max g r} K where
  obj := Rep.of (smoothInduced (I.refinement H) (I.directCoefficient H ξ))
  adm := I.direct_admissible S h
  op := I.directOperator S A

theorem matches_directPiece (h : IsAdmissible (smoothInduced H ξ)) :
    I.Matches A (I.directPiece S A h).obj.ρ (I.directPiece S A h).op := by
  refine ⟨(E).symm, fun v z => ?_⟩
  change eval I.P _ ((E).symm (E (I.operator A ((E).symm v)))) z = _
  rw [Representation.Equiv.symm_apply_apply]
  rfl

end Models

section Terms
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {D : IndexTwo K}
    {G' : Type g'} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    {K' : Subgroup G'} [LocallyCompactSpace K'] [NonarchimedeanGroup K']
    {D' : IndexTwo K'} (I : InductionChart D D') (S : I.Splitting)
    {ι : Type i} [Fintype ι] [LinearOrder ι] (C : IndexTwo.TerminalData D' ι)
    (A : SmoothRep.{0,g',max g' r} ℂ G') {d : ℕ} (E' : ExactTerminal C A d)
    {t : Finset ι} (ht : t.map C.action.a.toEmbedding = t)

local notation "R" => SmoothRep.restrictSubgroup K' A
local notation "ξt" => Complex.coefficientRepresentation C.P C.M C.U C.dec C.closed R t

/-- The longest piece associated to a stable Levi term. -/
def longestPiece : Piece.{g,max g g' r} K :=
  I.directPiece S (ξ := ξt) (termExtension C A ht) (termAdmissible E'.degrees t)

/-- The outside action on the direct model descends the actual action on the
Levi input to the Jacquet coefficient. -/
theorem longestPiece_eval
    (f : SmoothFunctions (I.refinement (C.P t)) (I.directCoefficient (C.P t) ξt)) (x : K) :
    eval (I.refinement (C.P t)) _ ((I.longestPiece S C A E' ht).op f) x =
      valueMap C.action R R (A.representation D'.ε) (C.component A) ht
        (eval (I.refinement (C.P t)) _ f (D.conjugation x)) := by
  refine I.directOperator_eval S (ξ := ξt) (termExtension C A ht) _ ?_ f x
  intro y
  change eval (C.P t) ξt (termTransport C.dec C.closed C.action R R
    (A.representation D'.ε) (C.component A) ht y) 1 = _
  rw [termTransport_eval, map_one]

theorem longestPiece_congr {u : Finset ι} (hu : u.map C.action.a.toEmbedding = u) (h : t = u) :
    I.longestPiece S C A E' ht = I.longestPiece S C A E' hu := by
  subst u
  rfl

end Terms
end InductionChart
section Unfold
variable {ι : Type i} [Fintype ι] [LinearOrder ι] {a : Equiv.Perm ι}
    {B : Type u} {J : Finset B} (e : J ≃ {i // i ≤ a i}) (ha : Function.Involutive a)

private def lower (i : ι) : {i // i ≤ a i} :=
  ⟨min i (a i), by
    rcases le_total i (a i) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h, ha i]⟩

/-- Recover the removed Levi roots from the retained folded roots in the
ambient indexing. Roots outside the Levi play no role. -/
def removed (b : Finset B) : Finset ι :=
  Finset.univ.filter fun i => (e.symm (lower ha i)).val ∉ b

theorem removed_stable (b : Finset B) : (removed e ha b).map a.toEmbedding = removed e ha b := by
  have step (i : ι) : a i ∈ removed e ha b ↔ i ∈ removed e ha b := by
    have h : lower ha (a i) = lower ha i := by
      apply Subtype.ext
      change min (a i) (a (a i)) = min i (a i)
      rw [ha i, min_comm]
    simp [removed, h]
  ext i
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp h
    exact (step j).mpr hj
  · exact fun h => Finset.mem_map.mpr ⟨a i, (step i).mpr h, ha i⟩

theorem removed_retained {t : Finset ι} (ht : t.map a.toEmbedding = t) :
    removed e ha ((retained e t).map (Function.Embedding.subtype (· ∈ J))) = t := by
  have hmem (i : ι) (hi : i ∈ t) : a i ∈ t := by
    rw [← ht]
    exact Finset.mem_map_of_mem _ hi
  ext i
  let j := e.symm (lower ha i)
  have hj : (e j).val ∈ t ↔ i ∈ t := by
    rw [show e j = lower ha i from e.apply_symm_apply _]
    change min i (a i) ∈ t ↔ i ∈ t
    rcases le_total i (a i) with h | h
    · rw [min_eq_left h]
    rw [min_eq_right h]
    exact ⟨fun hi => ha i ▸ hmem (a i) hi, hmem i⟩
  rw [removed, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
  change (Function.Embedding.subtype (· ∈ J) j ∉
    (retained e t).map (Function.Embedding.subtype (· ∈ J))) ↔ _
  rw [Finset.mem_map', mem_retained, not_not, hj]

end Unfold

section Family
variable {L : LocalGroup.{g}}
  [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
  {D : IndexTwo L.identity.toSubgroup}
  {ι : Type i} [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
  {L' : LocalGroup.{g'}}
  [LocallyCompactSpace L'.identity.toSubgroup] [NonarchimedeanGroup L'.identity.toSubgroup]
  {D' : IndexTwo L'.identity.toSubgroup}
  {ι' : Type i'} [Fintype ι'] [LinearOrder ι'] (C' : IndexTwo.TerminalData D' ι')
  (M' : L'.AubertModels.{g',max g' r'}) {d : ℕ}
  {B : Type u} [Fintype B] (e : B ≃ {i // i ≤ C.action.a i})
  (p : Finset ι) (e' : retained e p ≃ {i // i ≤ C'.action.a i})
  {W : Type w} [Group W] [Fintype W] {N : CoxeterMatrix B} (cs : CoxeterSystem N W)
  {U : Type r} [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ L.X U)
  (π' : L'.Irr.{g',max g' r'}) (E' : ExactTerminal C' (L'.model π') d)
  (I : InductionChart D D') (S : I.Splitting)

local notation "K" => L.identity.toSubgroup
local notation "J" => retained e p
variable (F : ∀ w : W, w ≠ longestRep cs (retained e p) → Finset B →
    Piece.{g,max g g' r'} L.identity.toSubgroup)

/-- Complete the family of fixed pieces by direct induction at the longest
representative. Only the other representatives require supplied models. -/
def withLongest (w : W) (b : Finset B) : Piece.{g,max g g' r'} (K) :=
  dite (w = longestRep cs (retained e p))
    (fun _ => InductionChart.longestPiece.{g,g',r',i'} I S C' (L'.model π') E'
      (removed_stable e' C'.square b))
    (fun h => F w h b)

theorem withLongest_eq {t : Finset ι'} (ht : t.map C'.action.a.toEmbedding = t) :
    withLongest C C' e p e' cs π' E' I S F (longestRep cs J)
      ((retained e' t).map (Function.Embedding.subtype (· ∈ J))) =
      I.longestPiece S C' (L'.model π') E' ht := by
  rw [withLongest, dite_eq_left rfl]
  exact I.longestPiece_congr S C' (L'.model π') E' _ ht (removed_retained e' C'.square ht)

/-- The entire family now needs only the assigned inducing coefficient to
satisfy the two model conditions in the simultaneous test transfer. -/
theorem inducedModels_withLongest
    (coeff : I.Matches (ComponentFamily.extension D' (M'.sharp π').representation)
      (ρ.comp (K).subtype) (ρ D.ε)) :
    InducedModels C C' M' e p e' cs ρ π' (withLongest C C' e p e' cs π' E' I S F) I := by
  refine ⟨fun t ht => ?_, coeff⟩
  dsimp only
  rw [withLongest_eq C C' e p e' cs π' E' I S F ht]
  exact I.matches_directPiece S (H := C'.P t)
    (ξ := Complex.coefficientRepresentation C'.P C'.M C'.U C'.dec C'.closed
      (SmoothRep.restrictSubgroup L'.identity.toSubgroup (L'.model π')) t)
    (termExtension C' (L'.model π') ht) (termAdmissible E'.degrees t)

/-- Twisted geometric expansion for a filtration with these explicit longest
pieces, using a simultaneous transfer on the opposite parabolic. -/
theorem geometricTerms_withLongest [Fintype ι]
    (μ : Measure (K)) [μ.IsHaarMeasure] (ν : Measure L'.identity.toSubgroup)
    [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (A : SmoothRep.{0,g,max g v} ℂ L.X) (E : ExactTerminal C A (p.card + d))
    (b : IsAdmissible (ρ.comp (K).subtype))
    (hν : ν = L'.haar.comap ((↑) : L'.identity.toSubgroup → L'.X))
    (filtered : FilteredTerms C e p cs A (withLongest C C' e p e' cs π' E' I S F))
    (coeff : I.Matches (ComponentFamily.extension D' (M'.sharp π').representation)
      (ρ.comp (K).subtype) (ρ D.ε)) :
    GeometricTerms C μ C' M' d ν e p e' cs ρ A π' E E' b :=
  geometricTerms_of_models C μ C' M' d ν e p e' cs ρ π' A E E' b _ I hν filtered
    (inducedModels_withLongest C C' M' e p e' cs ρ π' E' I S F coeff)

end Family
end Langlands.Endoscopy.CoTempered.ComponentEuler
