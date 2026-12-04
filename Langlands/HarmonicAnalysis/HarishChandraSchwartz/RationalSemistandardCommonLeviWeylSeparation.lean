import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylDescentStatement
import Langlands.Representation.Aubert.General.NormalizerRegularity

/-! # Separation of common-Levi Weyl conjugates at a regular twist -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Aubert.General
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Aubert.General

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {M : Subgroup H} (A : SmoothRep.{0, u, uV} ℂ M)

/-- The left normalizer coset of an actual conjugate is determined by the
isomorphism class of the conjugate of a regular representation. -/
theorem normalizerConjugate_left_difference_mem_of_regular
    (hA : IsNormalizerRegular A) (g g' : Subgroup.normalizer (M : Set H))
    (E : (normalizerConjugate g A).representation.Equiv (normalizerConjugate g' A).representation) :
    (g' : H) * (g : H)⁻¹ ∈ M := by
  let w := g'⁻¹ * g
  have hw (m : M) : normalizerConjugation w m =
      normalizerConjugation g ((normalizerConjugation g').symm m) := by
    apply Subtype.ext
    change ((g' : H)⁻¹ * (g : H))⁻¹ * (m : H) * ((g' : H)⁻¹ * (g : H)) =
      (g : H)⁻¹ * ((g' : H) * (m : H) * (g' : H)⁻¹) * (g : H)
    group
  let E' : (normalizerConjugate w A).representation.Equiv A.representation :=
    Representation.Equiv.mk E.toLinearEquiv (fun m => by
      have he := E.isIntertwining' ((normalizerConjugation g').symm m)
      change _ * A.representation (normalizerConjugation g ((normalizerConjugation g').symm m)) =
        A.representation (normalizerConjugation g' ((normalizerConjugation g').symm m)) * _ at he
      rw [← hw m, ContinuousMulEquiv.apply_symm_apply] at he
      exact he)
  have h := ((isNormalizerRegular_iff A).mp hA w).mp ⟨E'⟩
  have he := (Subgroup.mem_normalizer_iff''.mp g'.property)
    ((g' : H) * (g : H)⁻¹)
  apply he.mpr
  have H : (g' : H)⁻¹ * ((g' : H) * (g : H)⁻¹) * (g' : H) = (w : H)⁻¹ := by
    change _ = ((g' : H)⁻¹ * (g : H))⁻¹
    group
  rw [H]
  exact M.inv_mem h

end Langlands.Aubert.General

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

open WeylOrbits WeylDescent
open Aubert.General.RepresentedParabolic

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {p q : SemistandardSpectralIndex i}
  (hP : torusCentralizer i ≤ p.levi) (hQ : torusCentralizer i ≤ q.levi)
  (hEq : q.levi = p.levi) (d : CompactData p)

set_option hygiene false in
local notation "Lift" => CompactLift (p := p) (q := q) hP d.compact

include hQ hEq in
set_option maxHeartbeats 2600000 in
/-- Distinct compact lifts in the left target-Levi Weyl quotient give
inequivalent inducing representations at a normalizer-regular twist when
the two parabolics have the same literal Levi. -/
theorem commonLevi_conjugates_inequivalent
    (A : SmoothRep.{0, u, uV} ℂ (levi p)) (hA : IsNormalizerRegular A)
    (n n' : Lift) (hne : liftClass d hP n ≠ liftClass d hP n') :
    IsEmpty (((SmoothRep.pullback (leviPullback hP d.compact n) A).representation).Equiv
      (SmoothRep.pullback (leviPullback hP d.compact n') A).representation) := by
  let eL : levi q = levi p := congrArg SubgroupFunctor.rationalPointSubgroup hEq
  let e := subgroupCongrContinuous eL.symm
  let g (w : Lift) : Subgroup.normalizer (levi p : Set (rationalPoints G)) :=
    ⟨w.val, Subgroup.mem_normalizer_iff''.mpr (by
      intro x
      have hm := conjugationMembership hP d.compact w x
      rwa [eL] at hm)⟩
  refine ⟨fun E => hne ?_⟩
  have h (w : Lift) (m : levi p) : leviPullback hP d.compact w (e m) = normalizerConjugation (g w) m := by
    apply Subtype.ext
    rfl
  let E' : (normalizerConjugate (g n) A).representation.Equiv
      (normalizerConjugate (g n') A).representation :=
    Representation.Equiv.mk E.toLinearEquiv (fun m => by
      have he := E.isIntertwining' (e m)
      change _ * A.representation (leviPullback hP d.compact n (e m)) =
        A.representation (leviPullback hP d.compact n' (e m)) * _ at he
      rwa [h n m, h n' m] at he)
  have hm := normalizerConjugate_left_difference_mem_of_regular A hA (g n) (g n') E'
  have hm' : (n'.val : rationalPoints G) * (n.val : rationalPoints G)⁻¹ ∈ levi q := eL.symm ▸ hm
  apply (liftClass_eq_iff d hP n n').mpr
  change QuotientGroup.mk n'.val * (QuotientGroup.mk n.val : relativeWeylGroup i)⁻¹ ∈ _
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
  exact (mk_mem_semistandardLeviRelativeWeylSubgroup_iff i q.toLevi hQ _).mpr hm'

end Langlands.HarishChandraSchwartz.RationalSemistandard
