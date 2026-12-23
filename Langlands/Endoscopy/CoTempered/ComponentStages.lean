import Langlands.Endoscopy.CoTempered.ComponentTransfer
import Langlands.Representation.Induction.SmoothSplitStages
import Langlands.Representation.Induction.CharacterTwistProof

/-! # Outside transport through the refinement of a stable parabolic -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.InductionChart
open Langlands.Aubert.Twisted Langlands.Aubert.General Induction

universe g g' r y i
variable {G : Type g} [Group G] [TopologicalSpace G] {K : Subgroup G} {D : IndexTwo K}
    {G' : Type g'} [Group G'] [TopologicalSpace G'] {K' : Subgroup G'} {D' : IndexTwo K'}
    (I : InductionChart D D') (H : Subgroup K')

/-- A continuous Levi section. No choice of section enters the formula for
flattening an iterated induction. -/
structure Splitting where
  j : K' →* I.P
  continuous : Continuous j
  section_eq : ∀ l, I.p (j l) = l

/-- Preimage of the inner parabolic inside the outer parabolic. -/
def refinement : Subgroup K := (H.comap I.p).map I.P.subtype

theorem refinement_le : I.refinement H ≤ I.P := by
  rintro _ ⟨x, _, rfl⟩
  exact x.2

theorem mem_refinement (x : I.P) : x.val ∈ I.refinement H ↔ I.p x ∈ H := by
  constructor
  · rintro ⟨y, hy, e⟩
    have : y = x := Subtype.ext e
    exact this ▸ (show I.p y ∈ H from hy)
  · exact fun h => ⟨x, h, rfl⟩

section Stages
variable [IsTopologicalGroup G] [IsTopologicalGroup G']
    (S : I.Splitting) {X : Type r} [AddCommGroup X] [Module ℂ X] (ξ : Representation ℂ H X)

local notation "χ₀" => (Induction.SmoothCharacter.mk I.χ I.smooth)
local notation "ξ₀" => twist (I.χ.comp H.subtype) ξ

/-- Coefficient on the refinement, including the outer normalizing character. -/
abbrev directCoefficient := (ξ₀).comp
  (splitStagesProjection (I.refinement_le H) I.p (I.mem_refinement H))

private def innerTwist : Representation.Equiv
    ((twist I.χ (smoothInduced H ξ)).comp I.p)
    ((smoothInduced H (ξ₀)).comp I.p) where
  toLinearEquiv := (smoothInductionTwistEquiv H χ₀ ξ).toLinearEquiv
  isIntertwining' g := (smoothInductionTwistEquiv H χ₀ ξ).isIntertwining' (I.p g)

/-- Pass from iterated normalized induction to a single smooth induction. -/
def flatten : Representation.Equiv (I.induced (smoothInduced H ξ))
    (smoothInduced (I.refinement H) (I.directCoefficient H ξ)) :=
  (smoothInducedEquiv I.P (I.innerTwist H ξ)).trans
    (smoothSplitStagesEquiv (I.refinement_le H) I.p (I.mem_refinement H) I.continuous
      S.j S.continuous S.section_eq (ξ₀)).symm

theorem flatten_eval (f : SmoothFunctions I.P ((twist I.χ (smoothInduced H ξ)).comp I.p)) (x : K) :
    eval (I.refinement H) _ (I.flatten H S ξ f) x = eval H ξ (eval I.P _ f x) 1 := by
  unfold flatten
  rw [Representation.Equiv.trans_apply, smoothSplitStagesEquiv_symm_eval, smoothInducedEquiv_eval]
  change (I.χ 1 : ℂ) • eval H ξ (eval I.P _ f x) 1 = _
  rw [map_one, Units.val_one, one_smul]

variable {Y : Type y} [AddCommGroup Y] [Module ℂ Y] {σ : Representation ℂ K Y}
    {T : Module.End ℂ Y}

include S in
/-- Compare the outside operators by evaluating at the identity of the inner
group. The projection section need not commute with the involution. -/
theorem matches_of_direct (A : ECR.TwistedExtension D'.conjugation (smoothInduced H ξ))
    (B : Module.End ℂ X) (hB : ∀ f, eval H ξ (A.op f) 1 = B (eval H ξ f 1))
    (q : σ.Equiv (smoothInduced (I.refinement H) (I.directCoefficient H ξ)))
    (hq : ∀ v x, eval (I.refinement H) _ (q (T v)) x =
      B (eval (I.refinement H) _ (q v) (D.conjugation x))) : I.Matches A σ T := by
  let e := q.trans (I.flatten H S ξ).symm
  refine ⟨e, fun v x => ?_⟩
  have he (w : Y) : I.flatten H S ξ (e w) = q w :=
    (I.flatten H S ξ).apply_symm_apply (q w)
  have eq : e (T v) = I.operator A (e v) := by
    apply (I.flatten H S ξ).injective
    apply Induction.FiniteProductTensorBijective.smoothFunctions_ext
    intro z
    have eqv : eval (I.refinement H) _ (q v) (D.conjugation z) =
        eval H ξ (eval I.P _ (e v) (D.conjugation z)) 1 := by
      rw [← he v]
      exact I.flatten_eval H S ξ (e v) (D.conjugation z)
    refine Eq.trans (congrArg (fun f => eval (I.refinement H) (I.directCoefficient H ξ) f z)
      (he (T v))) ?_
    refine (hq v z).trans ((congrArg B eqv).trans ?_)
    refine Eq.trans ?_ (I.flatten_eval H S ξ (I.operator A (e v)) z).symm
    exact (hB (eval I.P _ (e v) (D.conjugation z))).symm
  rw [eq]
  rfl

end Stages

section Term
variable [IsTopologicalGroup G] [IsTopologicalGroup G']
    [LocallyCompactSpace K'] [NonarchimedeanGroup K'] (S : I.Splitting)
    {ι : Type i} [LinearOrder ι] (C : IndexTwo.TerminalData D' ι)
    (A : SmoothRep.{0,g',max g' r} ℂ G') {t : Finset ι}
    (ht : t.map C.action.a.toEmbedding = t)
    {Y : Type y} [AddCommGroup Y] [Module ℂ Y] {σ : Representation ℂ K Y}
    {T : Module.End ℂ Y}

local notation "R" => SmoothRep.restrictSubgroup K' A
local notation "ξt" => Complex.coefficientRepresentation C.P C.M C.U C.dec C.closed R t
local notation "B" => valueMap C.action R R (A.representation D'.ε) (C.component A) ht

include S in
/-- On a stable Levi term the map to check on the direct coefficient is the
ordinary descent of the outside action to Jacquet coinvariants. -/
theorem matches_term_of_direct
    (q : σ.Equiv (smoothInduced (I.refinement (C.P t)) (I.directCoefficient (C.P t) ξt)))
    (hq : ∀ v x, eval (I.refinement (C.P t)) _ (q (T v)) x =
      B (eval (I.refinement (C.P t)) _ (q v) (D.conjugation x))) :
    I.Matches (termExtension C A ht) σ T := by
  refine I.matches_of_direct (C.P t) S ξt (termExtension C A ht) B ?_ q hq
  intro f
  change eval (C.P t) ξt (termTransport C.dec C.closed C.action R R
    (A.representation D'.ε) (C.component A) ht f) 1 = _
  rw [termTransport_eval, map_one]

end Term
end Langlands.Endoscopy.CoTempered.ComponentEuler.InductionChart
