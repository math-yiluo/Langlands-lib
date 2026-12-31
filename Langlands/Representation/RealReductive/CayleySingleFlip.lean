import Langlands.Representation.RealReductive.CayleyComponentCoroots
import Langlands.Representation.RealReductive.CayleyTransformedCartan
import Langlands.Representation.RealReductive.CayleyVectorDescent

/-! # Realization of a single singular reflection by a change of sign -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup.CorootFamily
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ}
set_option maxHeartbeats 1800000
section Action
variable (F : R.CorootFamily n) {G' : Type w} [Group G'] [TopologicalSpace G']
  [IsTopologicalGroup G'] (S : RealReductiveGroup A G')

/-- Fix the common kernel and change the sign of just the indicated compact direction. -/
def IsSingleFlip (i : Fin n) (g : G') : Prop :=
  (∀ Z : F.h, (∀ j, (F.α j Z).re = 0) → S.ad g ((Z : R.lieAlgebra) : A) = (Z : R.lieAlgebra)) ∧
  ∀ j, S.ad g ((F.C j).compactDirection : A) =
    if j = i then -((F.C j).compactDirection : A) else ((F.C j).compactDirection : A)

variable {F} {t : LieSubalgebra ℝ R.lieAlgebra}

theorem IsTransformedCartan.realized_iff_singleFlip (ht : F.IsTransformedCartan t) (i : Fin n) :
    R.IsRealizedReflection S t ((F.C i).iteratedInverseCayleyRoot t) ↔ ∃ g, F.IsSingleFlip S i g := by
  let L := fun j => ((F.C j).compactDirection : A)
  let incl := R.lieAlgebra.toSubmodule.subtype
  constructor
  · rintro ⟨g,hg⟩
    have act (Y : t) (Z : F.h) (r : Fin n → ℝ)
        (he : (Y : R.lieAlgebra) = (Z : R.lieAlgebra) + ∑ j, r j • (F.C j).compactDirection) :
        S.ad g ((Y : R.lieAlgebra) : A) = ((Y : R.lieAlgebra) : A) - (2 * r i) • L i := by
      rw [S.ad_apply,hg Y,ht.reflection_apply i Y Z r he]
      rfl
    refine ⟨g,fun Z hZ => ?_,fun j => ?_⟩
    · have hm : (Z : R.lieAlgebra) ∈ t := (ht.2 _).mpr ⟨Z,hZ,0,by simp⟩
      simpa using act ⟨_,hm⟩ Z 0 (by simp)
    · have hj := act ⟨_,ht.mem_direction j⟩ 0 (fun k => if k = j then 1 else 0) (by simp [ite_smul])
      by_cases he : j = i
      · subst j
        simpa [L,two_smul,sub_add_eq_sub_sub] using hj
      · simpa [he,Ne.symm he] using hj
  · rintro ⟨g,hk,hd⟩
    refine ⟨g,fun Y => ?_⟩
    obtain ⟨Z,hZ,r,he⟩ := (ht.2 _).mp Y.property
    rw [← S.ad_apply,ht.reflection_apply i Y Z r he]
    have hY : ((Y : R.lieAlgebra) : A) = ((Z : R.lieAlgebra) : A) + ∑ j, r j • L j := by
      have e := congrArg incl he
      simp only [map_add,map_sum,map_smul] at e
      exact e
    change S.ad g ((Y : R.lieAlgebra) : A) = ((Y : R.lieAlgebra) : A) - (2 * r i) • L i
    have hterm (j : Fin n) : S.ad g (r j • L j) =
        r j • L j - if j = i then (2 * r i) • L i else 0 := by
      rw [map_smul,show S.ad g (L j) = _ from hd j]
      by_cases hj : j = i
      · subst j
        simp [L,mul_smul,two_smul]
      · simp [L,hj]
    rw [hY,map_add,hk Z hZ,map_sum]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    simp [add_sub_assoc]
end Action

/-- Testing the original compact directions suffices for all compact Cartans
through the series vector in the identity component. -/
theorem noRealizedSingularReflection_iff (F : R.identityComponent.CorootFamily n) :
    R.HasNoRealizedSingularReflection ((F.X : R.identityComponent.lieAlgebra) : A) ↔
      ∀ i g, ¬ F.IsSingleFlip R i g := by
  obtain ⟨t,ht⟩ := F.exists_transformedCartan
  constructor
  · intro h i g hg
    exact h t ht.1 ⟨_,ht.mem_X⟩ rfl _ (ht.transformedRoot i) (ht.transformedRoot_X i)
      ((ht.realized_iff_singleFlip R i).mpr ⟨g,hg⟩)
  intro h s hs X hx α ha hz hr
  have hc := hasAbelianCompactCentralizer_of_real_roots F.hh F.α F.hr F.ho F.X F.hcov
  have he := hc.cartan_eq hs ht.1 X hx ⟨_,ht.mem_X⟩ rfl
  subst s
  have hX : X = ⟨_,ht.mem_X⟩ := Subtype.ext (Subtype.ext hx)
  subst X
  obtain ⟨i,hi⟩ := ht.cover α ha hz
  have hα : R.identityComponent.IsRealizedReflection R t ((F.C i).iteratedInverseCayleyRoot t) := by
    rcases hi with rfl | rfl
    · exact hr
    obtain ⟨g,hg⟩ := hr
    refine ⟨g,fun Y => ?_⟩
    simpa only [R.identityComponent.rootReflection_apply,R.identityComponent.corootVector_neg ht.1.2,
      LinearMap.neg_apply,map_neg,neg_neg,Complex.neg_im,mul_neg,neg_smul,smul_neg] using hg Y
  obtain ⟨g,hg⟩ := (ht.realized_iff_singleFlip R i).mp hα
  exact h i g hg
end Langlands.RealReductive.RealReductiveGroup.CorootFamily
