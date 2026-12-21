import Langlands.Representation.Aubert.Twisted.NormalizedSupports

/-! # Functoriality of the inclusions for normalized induction -/

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Aubert.Twisted.IndexTwo.Parabolic
open Langlands.Aubert.General CategoryTheory

universe g r s
variable {G : Type g} [Group G] [TopologicalSpace G] {K : OpenSubgroup G} (D : IndexTwo K.toSubgroup)

section Evaluation
open Langlands.Induction
variable [IsTopologicalGroup G] {P : Subgroup G}
    {V : Type r} [AddCommGroup V] [Module ℂ V] {W : Type s} [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ P V}

private theorem pair_eval {hε : D.ε ∈ P} {π π' : Representation ℂ (P.subgroupOf K.toSubgroup) W}
    (e : π = π') (c : CoefficientPair K D P hε σ π')
    (f : SmoothFunctions _ π) (x : K) :
    eval P σ ((show D.SupportModel (smoothInduced P σ) (smoothInduced _ π) from by
      rw [e]; exact c.induced).inc f) x = c.inc (eval _ π f x) := by
  subst π'
  exact c.inclusion_eval f x

private theorem inside_eval (hP : P ≤ K.toSubgroup) {π : Representation ℂ (P.subgroupOf K.toSubgroup) V}
    (e : π = openSubgroupInducingRepresentation P K σ)
    (f : SmoothFunctions _ π) (x : K) :
    eval P σ ((show D.SupportModel (smoothInduced P σ) (smoothInduced _ π) from by
      rw [e]; exact inducedModel K D P σ hP).inc f) x = eval _ π f x := by
  subst π
  exact congrArg (fun a => eval _ (openSubgroupInducingRepresentation P K σ) a x)
    (restrict_include K P σ hP f)

private theorem outside_eval (hP : P ≤ K.toSubgroup) {π : Representation ℂ (P.subgroupOf K.toSubgroup) V}
    (e : π = openSubgroupInducingRepresentation P K σ)
    (f : SmoothFunctions _ π) {x : G} (hx : x ∉ K) :
    eval P σ ((show D.SupportModel (smoothInduced P σ) (smoothInduced _ π) from by
      rw [e]; exact inducedModel K D P σ hP).inc f) x = 0 := by
  subst π
  let S := inducedModel K D P σ hP
  have h : S.proj.p (S.inc f) = S.inc f := by rw [← S.composite, S.retract]
  exact (congrArg (fun a => eval P σ a x) h.symm).trans (inducedModel_projection_out K D P σ hP _ hx)
end Evaluation

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
    {M : Subgroup G} (R : Parabolic K M)
    {A A' : SmoothRep.{0,g,r} ℂ M} {B B' : SmoothRep.{0,g,s} ℂ (K.toSubgroup.subgroupOf M)}

/-- The actual map between normalized inductions. -/
abbrev indMap (a : A ⟶ A') : R.ind A ⟶ R.ind A' := (normalizedInductionFunctor R.dec R.closed).map a

/-- Connected induction as a functor on the intersection inside the full Levi. -/
def ind₀Functor : SmoothRep.{0,g,s} ℂ (K.toSubgroup.subgroupOf M) ⥤ SmoothRep.{0,g,max g s} ℂ K.toSubgroup :=
  SmoothRep.pullbackFunctor (leviIntersection K.toSubgroup M) ⋙
    normalizedInductionFunctor R.dec₀ (R.closed.preimage continuous_subtype_val)

/-- Connected induction of a map on the first constituent. -/
abbrev ind₀Map (b : B ⟶ B') : R.ind₀ B ⟶ R.ind₀ B' :=
  R.ind₀Functor.map b

/-- Connected induction of a map when the whole Levi is connected. -/
abbrev indFirstMap (hM : M ≤ K.toSubgroup) (a : A ⟶ A') : R.indFirst hM A ⟶ R.indFirst hM A' :=
  (normalizedInductionFunctor R.dec₀ (R.closed.preimage continuous_subtype_val)).map
    ((SmoothRep.pullbackFunctor (subgroupOfContinuousEquiv hM)).map a)

/-- Evaluation of the normalized first inclusion is pointwise inclusion of coefficients. -/
theorem inducedPair_eval (hε : D.ε ∈ M)
    (S : (D.levi M hε).SupportModel A.representation B.representation) (f : R.ind₀ B) (x : K) :
    Induction.eval R.P (inducingRepresentation R.dec R.closed A)
        ((R.inducedPair D hε (A := A) (B := B) S).inc f) x =
      S.inc (Induction.eval _ (inducingRepresentation R.dec₀ (R.closed.preimage continuous_subtype_val)
        (SmoothRep.pullback (leviIntersection K.toSubgroup M) B)) f x) :=
  pair_eval D (R.inducing₀ B) (leviPair K D R.P (R.dec.levi_le hε) R.dec.projection R.projection_mem S
    (HaarModulus.closedHalfCharacter R.U R.closed R.P R.dec.le_normalizer)
    (R.dec.projection_levi ⟨D.ε,hε⟩)) f x

/-- A map of Levi representations respecting the chosen first inclusions induces
a map respecting the corresponding first inclusions on the full group. -/
theorem inducedPair_inc (hε : D.ε ∈ M)
    (S : (D.levi M hε).SupportModel A.representation B.representation)
    (S' : (D.levi M hε).SupportModel A'.representation B'.representation)
    (a : A ⟶ A') (b : B ⟶ B') (h : ∀ x : B, SmoothRep.hom a (S.inc x) = S'.inc (SmoothRep.hom b x))
    (f : R.ind₀ B) :
    SmoothRep.hom (R.indMap a) ((R.inducedPair D hε (A := A) (B := B) S).inc f) =
      (R.inducedPair D hε (A := A') (B := B') S').inc (SmoothRep.hom (R.ind₀Map b) f) := by
  apply (stableModel K D R.P (inducingRepresentation R.dec R.closed A') (R.dec.levi_le hε)).injective
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change SmoothRep.hom a (Induction.eval R.P (inducingRepresentation R.dec R.closed A)
      ((R.inducedPair D hε (A := A) (B := B) S).inc f) x) =
    Induction.eval R.P (inducingRepresentation R.dec R.closed A')
      ((R.inducedPair D hε (A := A') (B := B') S').inc (SmoothRep.hom (R.ind₀Map b) f)) x
  erw [R.inducedPair_eval D hε S, R.inducedPair_eval D hε S']
  exact h _

private theorem first_eq (hM : M ≤ K.toSubgroup) (A : SmoothRep.{0,g,r} ℂ M) :
    inducingRepresentation R.dec₀ (R.closed.preimage continuous_subtype_val)
      (SmoothRep.pullback (subgroupOfContinuousEquiv hM) A) =
      Induction.openSubgroupInducingRepresentation R.P K (inducingRepresentation R.dec R.closed A) := by
  unfold inducingRepresentation
  rw [R.half]
  apply MonoidHom.ext
  intro p
  change (HaarModulus.closedHalfCharacter R.U R.closed R.P R.dec.le_normalizer
    (K.toSubgroup.subtype.subgroupComap R.P p) : ℂ) •
      A.representation (subgroupOfContinuousEquiv hM (R.dec₀.projection p)) =
    (_ : ℂ) • A.representation (R.dec.projection (K.toSubgroup.subtype.subgroupComap R.P p))
  rw [R.projection]
  rfl

/-- A Levi map commutes with extension by zero for normalized induction. -/
theorem inducedInside_inc (hM : M ≤ K.toSubgroup) (a : A ⟶ A') (f : R.indFirst hM A) :
    SmoothRep.hom (R.indMap a) ((R.inducedInside D hM A).inc f) =
      (R.inducedInside D hM A').inc (SmoothRep.hom (R.indFirstMap hM a) f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change SmoothRep.hom a (Induction.eval R.P (inducingRepresentation R.dec R.closed A)
      ((R.inducedInside D hM A).inc f) x) =
    Induction.eval R.P (inducingRepresentation R.dec R.closed A')
      ((R.inducedInside D hM A').inc (SmoothRep.hom (R.indFirstMap hM a) f)) x
  by_cases hx : x ∈ K
  · exact (congrArg (SmoothRep.hom a) (inside_eval D (R.inside_of_levi hM) (R.first_eq hM A) f
      ⟨x,hx⟩)).trans (inside_eval D (R.inside_of_levi hM) (R.first_eq hM A')
        (SmoothRep.hom (R.indFirstMap hM a) f) ⟨x,hx⟩).symm
  · exact (congrArg (SmoothRep.hom a) (outside_eval D (R.inside_of_levi hM) (R.first_eq hM A) f hx)).trans
      ((map_zero (SmoothRep.hom a)).trans (outside_eval D (R.inside_of_levi hM) (R.first_eq hM A')
        (SmoothRep.hom (R.indFirstMap hM a) f) hx).symm)

end Langlands.Aubert.Twisted.IndexTwo.Parabolic
