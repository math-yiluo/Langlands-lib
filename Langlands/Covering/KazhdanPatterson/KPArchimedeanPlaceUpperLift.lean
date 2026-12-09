import Langlands.Covering.GenuineBorelUnipotentSplitting
import Langlands.Covering.KazhdanPatterson.UnipotentLifts
import Langlands.Global.ArchimedeanPlaceModel

/-! # Upper unitriangular lifts at an archimedean place -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Langlands.GeneralLinear Langlands.Global
open Langlands.Covering.GenuineAutomorphic

universe u w

namespace Langlands.Global.ArchimedeanPlaceModel

variable {K : Type u} [Field K] [NumberField K] {L : Type} [RCLike L] {r : ℕ}
  (P : ArchimedeanPlaceModel K L)

/-- Insertion into one archimedean component preserves upper unitriangular matrices. -/
theorem inclusion_mem_upperUnipotent {g : GeneralLinear r L}
    (hg : g ∈ Langlands.GeneralLinear.upperUnipotent r L) :
    P.inclusion r g ∈ Langlands.GeneralLinear.upperUnipotent r (Adeles K) := by
  rw [mem_upperUnipotent_iff] at hg ⊢
  constructor
  · intro i j hji
    apply Prod.ext
    · funext v
      change completionComponent v (P.inclusion r g) i j = 0
      rcases eq_or_ne v P.place with rfl | hv
      · apply P.ringEquiv.injective
        change P.component (P.inclusion r g) i j = P.ringEquiv 0
        rw [P.component_inclusion, map_zero]
        exact hg.1 i j hji
      · rw [P.completionComponent_inclusion_of_ne g hv]
        exact Matrix.one_apply_ne (ne_of_gt hji)
    · change AdelicGL.finite K r (P.inclusion r g) i j = 0
      rw [P.finite_inclusion]
      exact Matrix.one_apply_ne (ne_of_gt hji)
  · intro i
    apply Prod.ext
    · funext v
      change completionComponent v (P.inclusion r g) i i = 1
      rcases eq_or_ne v P.place with rfl | hv
      · apply P.ringEquiv.injective
        change P.component (P.inclusion r g) i i = P.ringEquiv 1
        rw [P.component_inclusion, map_one]
        exact hg.2 i
      · rw [P.completionComponent_inclusion_of_ne g hv]
        exact Matrix.one_apply_eq i
    · change AdelicGL.finite K r (P.inclusion r g) i i = 1
      rw [P.finite_inclusion]
      exact Matrix.one_apply_eq i

/-- Insertion restricted to the upper unitriangular subgroups. -/
def upperUnipotentInclusion :
    Langlands.GeneralLinear.upperUnipotent r L →*
      Langlands.GeneralLinear.upperUnipotent r (Adeles K) :=
  ((P.inclusion r).comp (Langlands.GeneralLinear.upperUnipotent r L).subtype).codRestrict _
    (fun u => P.inclusion_mem_upperUnipotent u.property)

variable {E : Type w} [Group E] (p : E →* AdelicGL K r)

/-- The preimage of the group supported at one archimedean place. -/
def coveredFactor : Subgroup E :=
  (P.inclusion r).range.comap p

/-- The projection of the covered factor onto the archimedean matrix group. -/
def coveredFactorProjection : P.coveredFactor p →* GeneralLinear r L :=
  P.component.comp (p.comp (P.coveredFactor p).subtype)

theorem inclusion_coveredFactorProjection (y : P.coveredFactor p) :
    P.inclusion r (P.coveredFactorProjection p y) = p y := by
  obtain ⟨z, hz⟩ := y.property
  change P.inclusion r (P.component (p y)) = p y
  rw [← hz, P.component_inclusion]

theorem coveredFactorProjection_surjective (hsurj : Function.Surjective p) :
    Function.Surjective (P.coveredFactorProjection p) := by
  intro x
  obtain ⟨y, hy⟩ := hsurj (P.inclusion r x)
  refine ⟨⟨y, ⟨x, hy.symm⟩⟩, ?_⟩
  change P.component (p y) = x
  rw [hy, P.component_inclusion]

theorem coveredFactorProjection_ker (y : P.coveredFactor p)
    (hy : y ∈ (P.coveredFactorProjection p).ker) : (y : E) ∈ p.ker := by
  change P.coveredFactorProjection p y = 1 at hy
  change p y = 1
  rw [← P.inclusion_coveredFactorProjection p, hy, map_one]

theorem coveredFactorProjection_ker_le_center (hc : p.ker ≤ Subgroup.center E) :
    (P.coveredFactorProjection p).ker ≤ Subgroup.center (P.coveredFactor p) := by
  intro y hy
  exact Subgroup.mem_center_iff.mpr fun z =>
    Subtype.ext (Subgroup.mem_center_iff.mp (hc (P.coveredFactorProjection_ker p y hy)) z.val)

theorem coveredFactorProjection_ker_pow {n : ℕ} (hk : ∀ z ∈ p.ker, z ^ n = 1)
    (y : P.coveredFactor p) (hy : y ∈ (P.coveredFactorProjection p).ker) : y ^ n = 1 :=
  Subtype.ext (hk y (P.coveredFactorProjection_ker p y hy))

end Langlands.Global.ArchimedeanPlaceModel

namespace Langlands.KazhdanPatterson

variable {K : Type u} [Field K] [NumberField K] {L : Type} [RCLike L] {r : ℕ}
  (P : ArchimedeanPlaceModel K L) {E : Type w} [Group E] (p : E →* AdelicGL K r)

/-- The upper unitriangular splitting of the factor over an archimedean place agrees
with the restriction of the adelic upper unitriangular splitting. -/
def KPArchimedeanPlaceUpperLiftStatement : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (hsurj : Function.Surjective p)
    (hc : p.ker ≤ Subgroup.center E) (hk : ∀ z ∈ p.ker, z ^ n = 1),
    let q := P.coveredFactorProjection p
    let l := (glUpperUnipotentSplitting n (Nat.cast_ne_zero.mpr hn.ne' : (n : L) ≠ 0)
      q (P.coveredFactorProjection_surjective p hsurj)
      (P.coveredFactorProjection_ker_le_center p hc)
      (P.coveredFactorProjection_ker_pow p hk)).default
    let A := borelUnipotentSplitting hc hk hn hsurj
    (P.coveredFactor p).subtype.comp l.val = A.val.comp P.upperUnipotentInclusion

theorem kpArchimedeanPlaceUpperLift : KPArchimedeanPlaceUpperLiftStatement P p := by
  intro n hn hsurj hc hk
  let q := P.coveredFactorProjection p
  have hnL : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let l := (glUpperUnipotentSplitting n hnL q (P.coveredFactorProjection_surjective p hsurj)
    (P.coveredFactorProjection_ker_le_center p hc) (P.coveredFactorProjection_ker_pow p hk)).default
  let A := borelUnipotentSplitting hc hk hn hsurj
  change (P.coveredFactor p).subtype.comp l.val = A.val.comp P.upperUnipotentInclusion
  apply hom_eq_of_pow_surjective hc hk (upperUnipotentPowerEquiv n hnL).surjective
  intro u
  change p (l.val u : E) = p (A.val (P.upperUnipotentInclusion u))
  rw [← P.inclusion_coveredFactorProjection p (l.val u), A.property]
  exact congrArg (P.inclusion r) (l.property u)

end Langlands.KazhdanPatterson
