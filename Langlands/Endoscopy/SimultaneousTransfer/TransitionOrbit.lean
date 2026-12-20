import Langlands.Endoscopy.SimultaneousTransfer.Transition
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.QuotientCompatibleScaling

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme QuotientIntegration
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u
open Langlands.AlgebraicGeometry.PointTopology
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {H J K V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left] [IsAffine V.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType K.X.hom]
  {θ : H ≅ H} {φ : J ≅ J} {σ : K ≅ K} {ψ : V ≅ V}
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ} {S : Stable E} {T : Stable B}

/-- A common strongly regular point, with strong regularity also required on the base. -/
def ChartIso.paired (I : ChartIso θ σ) (E : Auxiliary θ φ) (B : Auxiliary σ ψ)
    (p : Regular φ) (q : Regular ψ) : Prop :=
  I.map (E.project p.val) = B.project q.val ∧ Nonempty (RegularModel θ (E.project p.val))

/-- Each projection of the paired locus contains a dense open set. -/
def TransitionDensityStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (H J K V : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine J.X.left] [IsAffine V.X.left]
    [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType V.X.hom]
    (θ : H ≅ H) (φ : J ≅ J) (σ : K ≅ K) (ψ : V ≅ V)
    (E : Auxiliary θ φ) (B : Auxiliary σ ψ) (I : ChartIso θ σ),
    Dense (interior {p | ∃ q, I.paired E B p q}) ∧ Dense (interior {q | ∃ p, I.paired E B p q})

/-- The isomorphism used to transport the downstairs Haar measures. -/
def ChartIso.points (I : ChartIso θ σ) : rationalPoints H ≃ₜ* rationalPoints K where
  toMulEquiv := rationalPoints.mapEquiv I.group
  continuous_toFun := continuous_rationalPointMap F I.group.hom.hom.hom
  continuous_invFun := continuous_rationalPointMap F I.group.inv.hom.hom

namespace Transition
variable [IsAffineHom H.X.hom] [IsAffineHom K.X.hom] (L : Transition S T) (I : ChartIso θ σ)

/-- Alignment of the two measure systems and compatibility of the multiplier
with simultaneous rational and geometric conjugation. -/
structure Aligned : Prop where
  base_eq : ∀ x, L.base x = I.map x
  haar : MeasurePreserving I.points S.dg T.dg
  neutral : ∀ (p : Regular φ) (q : Regular ψ), I.map (E.project p.val) = B.project q.val →
    ∃ e : neutralPoints (S.projection p).i ≃ₜ* neutralPoints (T.projection q).i,
      (∀ x, (e x).val = I.points x.val) ∧ MeasurePreserving e (S.measures p).dh (T.measures q).dh
  disc : ∀ x, sqrtDiscriminant σ (I.map x) = sqrtDiscriminant θ x
  orbit : ∀ p q, I.map (E.project p) = B.project q → ∀ x,
    I.map (E.project (S.action.act x p)) = B.project (T.action.act (I.points x) q) ∧
      L.weight (S.action.act x p) (T.action.act (I.points x) q) = L.weight p q
  stable : ∀ p q r z, I.map (E.project p) = B.project q → I.map (E.project r) = B.project z →
    I.joint E B p q r z → L.weight r z = L.weight p q

variable {L I} (h : S.Converges) (k : T.Converges)

/-- Transport of each normalized integral, with the entire quotient measure
obtained by uniqueness in the Weil formula. -/
theorem Aligned.individual (a : L.Aligned I) (p : Regular φ) (q : Regular ψ)
    (pq : I.map (E.project p.val) = B.project q.val) (f : E.testSpace S.χ) :
    T.normalized k q (L.tests f) = (L.weight p.val q.val : ℂ) * S.normalized h p f := by
  let A := neutralPoints (S.projection p).i
  let C := neutralPoints (T.projection q).i
  obtain ⟨e, he, me⟩ := a.neutral p q pq
  have mem (x : rationalPoints H) : I.points x ∈ C ↔ x ∈ A := by
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := e.surjective ⟨_, hx⟩
      have eq : y.val = x := I.points.injective ((he y).symm.trans (congrArg Subtype.val hy))
      exact eq ▸ y.property
    · intro hx
      rw [← show (e ⟨x, hx⟩).val = I.points x from he _]
      exact (e _).property
  let Q : LeftQuotient A ≃ₜ LeftQuotient C :=
    Homeomorph.Quotient.congr I.points.toHomeomorph (by
      intro x y
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
      change y * x⁻¹ ∈ A ↔ I.points y * (I.points x)⁻¹ ∈ C
      rw [← map_inv, ← map_mul, mem])
  let m := S.measures p
  let n := T.measures q
  have mp : MeasurePreserving Q m.ν n.ν := by
    have comp := isCompatible_map_equiv I.points A C e he Q (fun _ => rfl) S.dg m.dh m.ν m.compat
    rw [a.haar.map_eq] at comp
    have same (dh : Measure C) [dh.IsMulRightInvariant] (eq : dh = n.dh)
        (hc : IsCompatible C T.dg dh (Measure.map Q m.ν)) : Measure.map Q m.ν = n.ν := by
      subst dh
      exact IsCompatible.unique n.closed hc n.compat
    let := isMulRightInvariant_map e (S.measures p).dh
    exact ⟨Q.continuous.measurable, same _ me.map_eq comp⟩
  let g := B.restriction T.χ T.action q (T.projection q) (L.tests f)
  let l := E.restriction S.χ S.action p (S.projection p) f
  have val (z : LeftQuotient A) : g (Q z) = (L.weight p.val q.val : ℂ) * l z := by
    induction z using Quotient.inductionOn with
    | h x =>
      change (L.tests f).val (T.action.act (I.points x) q.val) = _ * f.val (S.action.act x p.val)
      obtain ⟨hx, hw⟩ := a.orbit p.val q.val pq x
      rw [L.tests_apply f ((a.base_eq _).trans hx), hw]
  have integral : (∫ z, g z ∂n.ν) = (L.weight p.val q.val : ℂ) * ∫ z, l z ∂m.ν := by
    refine (MeasurePreserving.integral_comp' (f := Q.toMeasurableEquiv) mp g).symm.trans ?_
    change (∫ z, g (Q z) ∂m.ν) = _
    simp_rw [val]
    exact integral_const_mul _ _
  change sqrtDiscriminant σ (B.project q.val) * (∫ z, g z ∂n.ν) =
    _ * (sqrtDiscriminant θ (E.project p.val) * (∫ z, l z ∂m.ν))
  rw [integral, ← pq, a.disc, mul_left_comm]

variable [CharZero F] [LocallyOfFiniteType V.X.hom]

/-- The stable sum transforms by the same scalar as an individual orbital integral. -/
theorem Aligned.evaluation (a : L.Aligned I) (coh : T.Coherent)
    (cov : StableCovarianceStatement.{u}) (classes : TransitionClassStatement.{u})
    (p : Regular φ) (q : Regular ψ) (pq : I.paired E B p q) (f : E.testSpace S.χ) :
    (T.tests k).orbital q (L.tests f) = (L.weight p.val q.val : ℂ) * (S.tests h).orbital p f := by
  let R := S.representatives p
  obtain ⟨U, e, he⟩ := classes H J K V θ φ σ ψ E B I p q pq.1 pq.2 R
  have st : geometricConjugate ψ (B.includeCenter 1 * q.val) q.val := by
    rw [map_one, one_mul]
    exact ⟨1, ((rationalTwist _).centralizer _).one_mem⟩
  have rep := cov K V σ ψ B T coh k q q 1 st U (T.representatives q)
  simp only [map_one, inv_one, Units.val_one, one_smul] at rep
  change (∑ z ∈ (T.representatives q).reps, T.normalized k z) (L.tests f) =
    _ * (∑ r ∈ R.reps, S.normalized h r) f
  rw [rep, LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum,
    ← Finset.sum_attach U.reps, ← Finset.sum_attach R.reps]
  symm
  apply Finset.sum_equiv e (by simp)
  intro r _
  obtain ⟨eq, joint⟩ := he r
  rw [a.individual h k r.val (e r).val eq f, a.stable _ _ _ _ pq.1 eq joint]

variable [LocallyOfFiniteType J.X.hom]

/-- Descent to stable quotients, characterized on tests and on all paired regular points. -/
theorem Aligned.descent (a : L.Aligned I) (coh : T.Coherent)
    (cov : StableCovarianceStatement.{u}) (classes : TransitionClassStatement.{u})
    (density : TransitionDensityStatement.{u})
    (lc : ∀ f, IsLocallyConstant (fun p : Regular φ => (S.tests h).orbital p f))
    (lc' : ∀ g, IsLocallyConstant (fun q : Regular ψ => (T.tests k).orbital q g)) :
    ∃! b : (S.tests h).Q ≃ₗ[ℂ] (T.tests k).Q,
      (∀ f, b ((S.tests h).classOf f) = (T.tests k).classOf (L.tests f)) ∧
      ∀ p q, I.paired E B p q → ∀ x,
        (T.tests k).eval q (b x) = (L.weight p.val q.val : ℂ) * (S.tests h).eval p x := by
  obtain ⟨u, v⟩ := density H J K V θ φ σ ψ E B I
  have d : Dense {p | ∃ q, I.paired E B p q} := u.mono interior_subset
  have d' : Dense {q | ∃ p, I.paired E B p q} := v.mono interior_subset
  have vanishes (A : Tests.{u,u}) (g : A.Test) : g ∈ A.kernel ↔ ∀ x, A.orbital x g = 0 := by
    rw [Tests.kernel, Submodule.mem_iInf]
    simp only [LinearMap.mem_ker]
  have ker (f : E.testSpace S.χ) :
      f ∈ (S.tests h).kernel ↔ L.tests f ∈ (T.tests k).kernel := by
    refine (vanishes (S.tests h) f).trans (Iff.trans ?_ (vanishes (T.tests k) (L.tests f)).symm)
    constructor
    · intro hf q
      refine congrFun (Continuous.ext_on d' (lc' (L.tests f)).continuous
        (continuous_const (y := (0 : ℂ))) ?_) q
      rintro z ⟨r, hr⟩
      exact (a.evaluation h k coh cov classes r z hr f).trans
        ((congrArg ((L.weight r.val z.val : ℂ) * ·) (hf r)).trans (mul_zero _))
    · intro hf p
      refine congrFun (Continuous.ext_on d (lc f).continuous
        (continuous_const (y := (0 : ℂ))) ?_) p
      rintro r ⟨z, hr⟩
      exact (mul_eq_zero.mp ((a.evaluation h k coh cov classes r z hr f).symm.trans
        (hf z))).resolve_left (Units.ne_zero _)
  have image : (S.tests h).kernel.map L.testEquiv.toLinearMap = (T.tests k).kernel := by
    ext g
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact (ker f).mp hf
    · intro hg
      refine ⟨L.testEquiv.symm g, (ker _).mpr ?_, L.testEquiv.apply_symm_apply g⟩
      change L.testEquiv (L.testEquiv.symm g) ∈ (T.tests k).kernel
      rwa [LinearEquiv.apply_symm_apply]
  let b := Submodule.Quotient.equiv (S.tests h).kernel (T.tests k).kernel L.testEquiv image
  refine ⟨b, ⟨fun _ => rfl, ?_⟩, ?_⟩
  · intro p q pq x
    obtain ⟨f, rfl⟩ := (S.tests h).kernel.mkQ_surjective x
    exact a.evaluation h k coh cov classes p q pq f
  · intro c hc
    apply LinearEquiv.ext
    intro x
    obtain ⟨f, rfl⟩ := (S.tests h).kernel.mkQ_surjective x
    exact hc.1 f

end Transition
end Langlands.Endoscopy.SimultaneousTransfer
