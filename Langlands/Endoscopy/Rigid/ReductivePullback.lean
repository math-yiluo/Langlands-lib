import Langlands.Endoscopy.Rigid.Abelianized
import Langlands.Endoscopy.Rigid.DerivedCentreStructure
import Langlands.GroupScheme.ZExtensionPullbackGeometry
import Langlands.GroupScheme.Reductive.TorusKernelAscent
import Langlands.GroupScheme.ZExtensionCentralSurjectionProof

/-! # Pullback of a z-extension of the quotient in a rigid reductive object -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.Rigid.ReductiveObject

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Quotient

variable {D G H P Z : GroupScheme (Spec (CommRingCat.of F))}
  {q : G ⟶ D} {p : H ⟶ D} {z : Z ⟶ G}

theorem quotient_zero (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range z) q) :
    z ≫ q = 0 := by
  apply Grp.hom_ext
  exact (mem_range_kernelι_iff q _).mp
    (hq.2.2.2 ▸ SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩)

/-- Base change in group schemes keeps the same full kernel. The two projection
identities specify its inclusion into the fibre product. -/
theorem quotient_pullback {r : P ⟶ G} {s : P ⟶ H} {j : Z ⟶ P}
    (hp : IsPullback r.hom.hom s.hom.hom q.hom.hom p.hom.hom)
    (hs : IsPullback r.hom.hom.left s.hom.hom.left q.hom.hom.left p.hom.hom.left)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range z) q)
    (hm : Mono z.hom.hom) (hc : IsCentral z) (hr : j ≫ r = z) (hj : j ≫ s = 0) :
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range j) s ∧
      Mono j.hom.hom ∧ IsCentral j ∧ IsClosedSubgroup j := by
  have hr' : j.hom.hom ≫ r.hom.hom = z.hom.hom := congrArg (fun a => a.hom.hom) hr
  have hj' : j.hom.hom ≫ s.hom.hom = 1 := congrArg (fun a => a.hom.hom) hj
  have hm' : Mono j.hom.hom := by
    have : Mono (j.hom.hom ≫ r.hom.hom) := hr'.symm ▸ hm
    exact mono_of_mono j.hom.hom r.hom.hom
  have hk : SubgroupFunctor.range (kernelι s) = SubgroupFunctor.range j := by
    apply SubgroupFunctor.ext
    intro T
    apply Subgroup.ext
    intro x
    rw [mem_range_kernelι_iff]
    constructor
    · intro hx
      have hmem : x ≫ r.hom.hom ∈ (SubgroupFunctor.range z).carrier T := by
        rw [← hq.2.2.2, mem_range_kernelι_iff, Category.assoc, hp.w,
          ← Category.assoc, hx, MonObj.one_comp]
      obtain ⟨a, ha⟩ := SubgroupFunctor.mem_range.mp hmem
      refine SubgroupFunctor.mem_range.mpr ⟨a, hp.hom_ext ?_ ?_⟩
      · rw [Category.assoc, hr', ha]
      · rw [Category.assoc, hj', MonObj.comp_one, hx]
    · intro hx
      obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hx
      rw [Category.assoc, hj', MonObj.comp_one]
  refine ⟨⟨MorphismProperty.of_isPullback hs hq.1, MorphismProperty.of_isPullback hs hq.2.1,
    MorphismProperty.of_isPullback hs hq.2.2.1, hk⟩, hm', ?_, ?_⟩
  · intro T x T' a w
    show _ * _ = _ * _
    apply hp.hom_ext
    · simp only [MonObj.mul_comp, Category.assoc, hr']
      exact (hc T x T' a (w ≫ r.hom.hom)).eq
    · simp only [MonObj.mul_comp, Category.assoc, hj', MonObj.comp_one, one_mul, mul_one]
  · have : IsSeparated H.X.hom := fieldSeparated F H
    have rep : (SubgroupFunctor.range (kernelι s)).IsRepresentedBy j := ⟨hm', hk.symm⟩
    rw [← rep.isoOfIsRepresentedBy_hom_comp (i₂ := kernelι s) ⟨inferInstance, rfl⟩]
    change IsClosedImmersion
      ((rep.isoOfIsRepresentedBy (i₂ := kernelι s) ⟨inferInstance, rfl⟩).hom.hom.hom.left ≫
        (kernelι s).hom.hom.left)
    set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
    infer_instance

/-- The fppf quotient of affine groups is surjective on geometric points. -/
theorem quotient_points [IsAlgClosed K] (hG : IsConnectedReductive G)
    (hD : IsConnectedReductive D) (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range z) q) :
    Function.Surjective (G.affinePointsTarget q (CommAlgCat.of F K)) := by
  have := hG.isAffineHom
  have := hD.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  have := hq.2.1
  have := hq.2.2.1
  exact affinePointsTarget_surjective_of_isAlgClosed K q

theorem quotient_kernel (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range z) q)
    (x : G.affinePoints (CommAlgCat.of F K)) :
    G.affinePointsTarget q (CommAlgCat.of F K) x = 1 ↔ x ∈ pointSubgroup K z := by
  change x ≫ q.hom.hom = 1 ↔ x ∈ (SubgroupFunctor.range z).carrier _
  rw [← hq.2.2.2, mem_range_kernelι_iff]

end Quotient

variable {X : ReductiveObject F} (hX : X.IsValid K)
  (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range X.z) X.q)
  (t : ZExtension X.Gbar)

/-- The central lift of the original finite subgroup to `G ×_{Ḡ} H`. -/
def pullZ (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range X.z) X.q)
    (t : ZExtension X.Gbar) : X.Z ⟶ subgroupIntersection X.q t.p :=
  pullback.lift X.z 0 (by rw [quotient_zero hq, zero_comp])

@[reassoc] theorem pullZ_fst : pullZ hq t ≫ subgroupIntersectionFst X.q t.p = X.z :=
  pullback.lift_fst _ _ _

@[reassoc] theorem pullZ_snd : pullZ hq t ≫ subgroupIntersectionSnd X.q t.p = 0 :=
  pullback.lift_snd _ _ _

include hX in
theorem pull_reductive : IsConnectedReductive (subgroupIntersection X.q t.p) := by
  let i : t.Z.toGrp ⟶ subgroupIntersection X.q t.p :=
    pullback.lift 0 t.i (by rw [zero_comp, t.isZExtension.inclusion_comp])
  have hi : i ≫ subgroupIntersectionSnd X.q t.p = t.i := pullback.lift_snd _ _ _
  have hj : i ≫ subgroupIntersectionFst X.q t.p = 0 := pullback.lift_fst _ _ _
  have hp := subgroupIntersection_isPullback_scheme X.q t.p
  obtain ⟨he, _, _, hc⟩ := quotient_pullback (subgroupIntersection_isPullback X.q t.p).flip
    hp.flip t.isZExtension.quotient t.isZExtension.closed.mono_overHom t.isZExtension.central hi hj
  have := hX.reductive.isAffineHom
  have := hX.reductive_bar.isAffineHom
  have := t.isZExtension.source_reductive.isAffineHom
  have : IsAffine t.H.X.left := isAffine_of_isAffineHom t.H.X.hom
  have : IsAffine X.Gbar.X.left := isAffine_of_isAffineHom X.Gbar.X.hom
  have : IsAffineHom (subgroupIntersectionFst X.q t.p).hom.hom.left :=
    MorphismProperty.of_isPullback hp.flip inferInstance
  have : IsAffineHom (subgroupIntersection X.q t.p).X.hom := by
    rw [← (subgroupIntersectionFst X.q t.p).hom.hom.w]
    infer_instance
  exact IsConnectedReductive.of_torusKernel i hc t.isZExtension.induced.isTorus he hX.reductive

/-- The rigid object above a z-extension of `Ḡ`. -/
def pull (hX : X.IsValid K)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range X.z) X.q)
    (t : ZExtension X.Gbar) : ReductiveObject F :=
  let a := chosenChoice F _ (pull_reductive hX t)
  ⟨X.Z, subgroupIntersection X.q t.p, t.H, a.derived, a.cover, pullZ hq t,
    subgroupIntersectionSnd X.q t.p, a.derivedInclusion, a.covering⟩

include hX in
theorem pull_quotient : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (pullZ hq t))
    (subgroupIntersectionSnd X.q t.p) ∧ Mono (pullZ hq t).hom.hom ∧ IsCentral (pullZ hq t) ∧
      IsClosedSubgroup (pullZ hq t) :=
  quotient_pullback (subgroupIntersection_isPullback X.q t.p)
    (subgroupIntersection_isPullback_scheme X.q t.p) hq hX.mono hX.central
    (pullZ_fst hq t) (pullZ_snd hq t)

theorem pull_valid [IsAlgClosed K] : (pull hX hq t).IsValid K := by
  obtain ⟨he, hm, hc, _⟩ := pull_quotient hX hq t
  have hr := pull_reductive hX t
  have hb := t.isZExtension.source_reductive
  exact ⟨hr, hb, hm, hc, hX.finite, (chosenChoice F _ hr).isCover,
    quotient_points hr hb he, quotient_kernel he⟩

end Langlands.Endoscopy.Rigid.ReductiveObject
