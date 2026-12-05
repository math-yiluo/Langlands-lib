import Langlands.Cohomology.ArtinComparison.BoundedCoveringSections

/-! # Local freeness of analytic algebras and bounded covering sections -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace Langlands.Cohomology.ArtinComparison

variable {R : Over (Spec (.of ℂ))}
variable {A : (complexPoints R).Sheaf CommRingCat}

/-- Linear combinations of sections using scalar holomorphic functions, after restricting the
generators to a smaller open. -/
def analyticSectionLinearCombination (s : complexHolomorphicSheaf R ⟶ A)
    {V W : Opens (complexPoints R)} (i : W ⟶ V) {d : ℕ} (e : Fin d → A.presheaf.obj (op V))
    (a : Fin d → complexHolomorphicSections R W) : A.presheaf.obj (op W) :=
  ∑ k, s.hom.app (op W) (a k) * A.presheaf.map i.op (e k)

/-- A sheaf of algebras over the scalar holomorphic sheaf is finite locally free when it has
local finite bases that remain bases of sections on every smaller open. -/
def IsFiniteLocallyFreeAnalyticAlgebra (s : complexHolomorphicSheaf R ⟶ A) : Prop :=
  ∀ r : complexPoints R, ∃ (V : Opens (complexPoints R)) (_ : r ∈ V) (d : ℕ)
    (e : Fin d → A.presheaf.obj (op V)), ∀ (W : Opens (complexPoints R)) (i : W ⟶ V),
      Function.Bijective (analyticSectionLinearCombination s i e)

variable {X : Over (Spec (.of ℂ))} {j : X ⟶ R} {T : TopCat} {π : T ⟶ complexPoints X}
variable {V W : Opens (complexPoints R)}

/-- Evaluation of a bounded holomorphic section at a point of the covering over its open. -/
def boundedCoveringEvaluate (r : W) (t : {t : T // coveringAmbientMap j π t = r.1}) :
    boundedCoveringSections j π W →ₐ[ℂ] ℂ where
  toFun f := f.1 r t
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem boundedCoveringSections_ext {f g : boundedCoveringSections j π W}
    (h : ∀ r t, boundedCoveringEvaluate r t f = boundedCoveringEvaluate r t g) : f = g :=
  Subtype.ext (funext fun r => funext (h r))

theorem boundedCoveringEvaluate_linearCombination (i : W ⟶ V) {d : ℕ}
    (e : Fin d → boundedCoveringSections j π V) (a : Fin d → complexHolomorphicSections R W)
    (r : W) (t : {t : T // coveringAmbientMap j π t = r.1}) :
    boundedCoveringEvaluate r t (analyticSectionLinearCombination (boundedCoveringSheafScalar j π)
        i e a) = ∑ k, (a k).1 r * (e k).1 (i r) t := by
  change boundedCoveringEvaluate r t
    (∑ k, boundedCoveringScalar j π W (a k) * boundedCoveringRestrict i (e k)) = _
  rw [map_sum]
  rfl

theorem HasLocallyFreeBoundedFunctions.finiteLocallyFreeAnalyticAlgebra
    (h : HasLocallyFreeBoundedFunctions j π) :
    IsFiniteLocallyFreeAnalyticAlgebra (boundedCoveringSheafScalar j π) := by
  intro r
  obtain ⟨V, hVo, hr, d, e, he, hV⟩ := h r
  let V' : Opens (complexPoints R) := ⟨V, hVo⟩
  let basis : Fin d → boundedCoveringSections j π V' :=
    fun k => ⟨coveringFibreFunctionsOf j π V' (e k), e k, he k, rfl⟩
  refine ⟨V', hr, d, basis, fun W i => ⟨?_, ?_⟩⟩
  · intro a b hab
    let c : Fin d → complexHolomorphicSections R W := a - b
    choose c' hc' hcc using fun k => exists_complexHolomorphicSections_extension (c k)
    have hzero (t : T) (ht : coveringAmbientMap j π t ∈ W) :
        ∑ k, c' k (coveringAmbientMap j π t) * e k t = 0 := by
      let r : W := ⟨coveringAmbientMap j π t, ht⟩
      let t' : {s : T // coveringAmbientMap j π s = r.1} := ⟨t, rfl⟩
      have hval := congrArg (boundedCoveringEvaluate r t') hab
      change boundedCoveringEvaluate r t'
          (analyticSectionLinearCombination (boundedCoveringSheafScalar j π) i basis a) =
        boundedCoveringEvaluate r t'
          (analyticSectionLinearCombination (boundedCoveringSheafScalar j π) i basis b) at hval
      rw [boundedCoveringEvaluate_linearCombination, boundedCoveringEvaluate_linearCombination] at hval
      change ∑ k, (a k).1 r * e k t = ∑ k, (b k).1 r * e k t at hval
      calc
        _ = ∑ k, ((a k).1 r - (b k).1 r) * e k t := by
          apply Finset.sum_congr rfl
          intro k _
          rw [hcc k r]
          rfl
        _ = 0 := by
          simp only [sub_mul, Finset.sum_sub_distrib]
          exact sub_eq_zero.mpr hval
    have hc := (hV W i.le W.isOpen).2 c' hc' hzero
    funext k
    apply Subtype.ext
    funext r
    exact sub_eq_zero.mp ((hcc k r).symm.trans (hc k r.1 r.2))
  · intro f
    obtain ⟨g, hg, heg⟩ := f.2
    obtain ⟨a, ha, hea⟩ := (hV W i.le W.isOpen).1 g hg
    let coeff : Fin d → complexHolomorphicSections R W := fun k =>
      ⟨fun r => a k r.1, fun r => ⟨a k, ha k r.1 r.2, Filter.Eventually.of_forall fun _ _ => rfl⟩⟩
    refine ⟨coeff, boundedCoveringSections_ext fun r t => ?_⟩
    rw [boundedCoveringEvaluate_linearCombination]
    have hf := congrFun (congrFun heg r) t
    obtain ⟨p, hp⟩ := r
    obtain ⟨t, ht⟩ := t
    change coveringAmbientMap j π t = p at ht
    subst p
    exact (hea t hp).symm.trans hf

end Langlands.Cohomology.ArtinComparison
