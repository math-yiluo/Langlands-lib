import Langlands.Endoscopy.CoTempered.MixedSeries
import Langlands.Endoscopy.GenericIntertwining.InducedStep
import Langlands.Representation.Aubert.General.InductionEmbeddings
import Langlands.Representation.Induction.SurjectivityProof

/-! # The long image under transitivity of normalized induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.UpperSeries
open GenericIntertwining Aubert.General

universe g r v w

namespace LongImage

/-- Recover the quotient of the inner long operator from the image in
its target and the chosen model of this image. -/
theorem quotient_exists {L : Type g} [Group L] {V : Type r} {Y : Type v} {Z : Type w}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
    {ρ : Representation ℂ L V} {π : Representation ℂ L Y} {σ : Representation ℂ L Z}
    (J : ρ.IntertwiningMap σ) (j : π.IntertwiningMap σ) (inj : Function.Injective j)
    (im : Set.range J = Set.range j) :
    ∃ q : ρ.IntertwiningMap π, Function.Surjective q ∧ j.comp q = J := by
  have h : ∀ x, ∃ y, j y = J x := fun x => by
    change J x ∈ Set.range j
    rw [← im]
    exact Set.mem_range_self _
  choose q hq using h
  let f : ρ.IntertwiningMap π :=
    { toLinearMap :=
        { toFun := q
          map_add' := fun x y => inj (by rw [hq, map_add, map_add, hq, hq])
          map_smul' := fun c x => inj (by simp only [hq, map_smul, RingHom.id_apply]) }
      isIntertwining' := fun l => LinearMap.ext fun x => inj (show j (q (ρ l x)) = j (π l (q x)) by
        rw [hq, J.isIntertwining, j.isIntertwining, hq]) }
  refine ⟨f, ?_, Representation.IntertwiningMap.ext (LinearMap.ext hq)⟩
  intro y
  have hy : j y ∈ Set.range J := by rw [im]; exact Set.mem_range_self _
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, inj ((hq x).trans hx)⟩

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {Q L U : Subgroup G}
  {K : OpenSubgroup G} (D : OuterParabolic Q L U)

private theorem smooth (B : SmoothRep.{0,g,r} ℂ L) :
    IsSmooth (inducingRepresentation D.split D.closedRadical B) :=
  (isSmooth_twist_iff _ _
    (HaarModulus.isOpen_ker_closedHalfCharacter U D.closedRadical Q D.split.le_normalizer)).mpr
      (isSmooth_comp D.split.projection D.continuous B.isSmooth)

theorem onto [T2Space G] (hc : IsCompact (K : Set G)) (hQ : IsClosed (Q : Set G))
    {A : SmoothRep.{0,g,r} ℂ L} {B : SmoothRep.{0,g,v} ℂ L}
    (q : A.representation.IntertwiningMap B.representation) (hq : Function.Surjective q) :
    Function.Surjective (normalizedInductionMap D.split D.closedRadical q) := by
  refine Induction.smoothInductionSurjectivity.{g,r,v} G ?_ Q hQ A B _ _ (smooth D A)
    (smooth D B) (Langlands.twistIntertwining
      (HaarModulus.closedHalfCharacter U D.closedRadical Q D.split.le_normalizer)
      { toLinearMap := q.toLinearMap
        isIntertwining' p := q.isIntertwining' (D.split.projection p) }) hq
  intro H
  exact ⟨K ⊓ H, hc.inter_right H.isClosed, fun _ h => h.2⟩

end LongImage

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [SecondCountableTopology G] {K : OpenSubgroup G}
  {P₁ P₀ I : Series.{g,r,0} ℂ K} {s : ℂ}

/-- Inner image data for one value of the parameter. The outer parabolic is
that of the intermediate series. The coordinate map on the direct target
acts pointwise on sections. -/
structure Inner (P₁ P₀ I : Series.{g,r,0} ℂ K) (s : ℂ) where
  D : OuterParabolic I.D.P I.D.M I.D.N
  S : Refinement D
  T : Refinement D
  A : SmoothRep.{0,g,r} ℂ S.M
  B : SmoothRep.{0,g,r} ℂ T.M
  source : (P₁.induced s).act.Equiv (S.direct A).representation
  target : (T.direct B).representation.Equiv (P₀.induced s).act
  value : B →ₗ[ℂ] P₀.A
  pointwise : ∀ f x, (target f).1.1 x = value (f.1.1 x)
  J : (S.inside A).representation.IntertwiningMap (T.inside B).representation
  j : (I.twisted s).representation.IntertwiningMap (T.inside B).representation
  inj : Function.Injective j
  im : Set.range J = Set.range j

namespace Inner

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable (C : Inner P₁ P₀ I s)

def long : (P₁.induced s).act.IntertwiningMap (P₀.induced s).act :=
  C.target.toIntertwiningMap.comp ((Refinement.induce C.J).comp C.source.toIntertwiningMap)

def inclusion : (I.induced s).act.IntertwiningMap (P₀.induced s).act :=
  C.target.toIntertwiningMap.comp ((C.T.expand C.B).symm.toIntertwiningMap.comp
    (normalizedInductionMap C.D.split C.D.closedRadical C.j))

theorem injective : Function.Injective C.inclusion :=
  C.target.toLinearEquiv.injective.comp
    ((C.T.expand C.B).symm.toLinearEquiv.injective.comp
      (normalizedInductionMap_injective C.D.split C.D.closedRadical C.j C.inj))

theorem eval (f : (I.induced s).Sec) (x : G) :
    (C.inclusion f).1.1 x = C.value ((C.j (f.1.1 x)).1.1 1) := by
  let g := normalizedInductionMap C.D.split C.D.closedRadical C.j f
  let y := (C.T.expand C.B).symm g
  change (C.target y).1.1 x = _
  rw [C.pointwise, ← C.T.slice_one C.B y x]
  have h : C.T.slice C.B x y = C.j (f.1.1 x) := by
    change (C.T.expand C.B ((C.T.expand C.B).symm g)).1.1 x = _
    rw [Representation.Equiv.apply_symm_apply]
    rfl
  rw [h]

def q := (LongImage.quotient_exists C.J C.j C.inj C.im).choose

def quotient : (P₁.induced s).act.IntertwiningMap (I.induced s).act :=
  (normalizedInductionMap C.D.split C.D.closedRadical C.q).comp
    ((C.S.expand C.A).toIntertwiningMap.comp C.source.toIntertwiningMap)

theorem onto [T2Space G] : Function.Surjective C.quotient :=
  (LongImage.onto C.D I.compact I.closed C.q
    (LongImage.quotient_exists C.J C.j C.inj C.im).choose_spec.1).comp
    ((C.S.expand C.A).toLinearEquiv.surjective.comp C.source.toLinearEquiv.surjective)

theorem factor : C.inclusion.comp C.quotient = C.long := by
  have h : C.j.comp C.q = C.J :=
    (LongImage.quotient_exists C.J C.j C.inj C.im).choose_spec.2
  unfold long
  rw [← h]
  rfl

end Inner

/-- The map on inducing values is independent of the unramified twist
after evaluation of the inner section at one. -/
def Image.ofInner [T2Space G] (C : ∀ s, Inner P₁ P₀ I s)
    {R : ∀ s, (P₁.induced s).act.IntertwiningMap (P₀.induced s).act}
    (hR : ∀ s, (C s).long = R s)
    (a : I.A →ₗ[ℂ] P₀.A)
    (ha : ∀ s (v : I.A), (C s).value (((C s).j v).1.1 1) = a v) :
    Image P₁ P₀ I R where
  quotient s := (C s).quotient
  onto s := (C s).onto
  inclusion s := (C s).inclusion
  injective s := (C s).injective
  factor s := (C s).factor.trans (hR s)
  value := a
  compact s f k := ((C s).eval f k).trans (ha s _)

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.UpperSeries
