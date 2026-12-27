import Langlands.Endoscopy.CoTempered.PacketImages

/-! # Recovering an image of a long operator by evaluation at one -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.UpperSeries
open GenericIntertwining
universe g r t
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {P₁ P₀ I : Series.{g,r,0} ℂ K}
  {V : Type t} [AddCommGroup V] [Module ℂ V]

/-- The translates of the value of the inner embedding detect every vector. -/
def Detects (I : Series.{g,r,0} ℂ K) (v : I.A →ₗ[ℂ] V) : Prop :=
  ∀ u, (∀ m, v (I.A.representation m u) = 0) → u = 0

namespace Detects
variable {v : I.A →ₗ[ℂ] V} (hv : Detects I v)

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- A nonzero evaluation on an irreducible Levi module has separating translates. -/
theorem of_irreducible (hi : I.A.representation.IsIrreducible) (hne : v ≠ 0) : Detects I v := by
  let U : Subrepresentation I.A.representation :=
    { toSubmodule := ⨅ m, LinearMap.ker (v.comp (I.A.representation m))
      apply_mem_toSubmodule m x hx := by
        refine (Submodule.mem_iInf _).mpr fun n => LinearMap.mem_ker.mpr ?_
        have h := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx (n * m))
        simpa only [LinearMap.comp_apply, map_mul, Module.End.mul_apply] using h }
  intro x hx
  have hu : x ∈ U.toSubmodule :=
    (Submodule.mem_iInf _).mpr fun m => LinearMap.mem_ker.mpr (hx m)
  rcases hi.eq_bot_or_eq_top U with h | h
  · rw [h] at hu
    exact (Submodule.mem_bot (R := ℂ)).mp hu
  · exfalso
    apply hne
    apply LinearMap.ext
    intro y
    have hy : y ∈ U.toSubmodule := by rw [h]; exact Submodule.mem_top
    have hh := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hy (1 : I.D.M))
    simpa only [LinearMap.comp_apply, map_one, Module.End.one_apply, LinearMap.zero_apply] using hh

omit [LocallyCompactSpace G] in
include hv in
theorem translate (w : Lift I.D I.D) : Detects (I.translate w) v := by
  intro u hu
  apply hv
  intro m
  have h := hu (w.levi m)
  change v (I.A.representation (w.levi.symm (w.levi m)) u) = 0 at h
  rwa [w.levi.symm_apply_apply] at h

include hv in
theorem section_zero (s : ℂ) (f : (I.induced s).Sec) (hf : ∀ x, v (f.1.1 x) = 0) : f = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  apply hv
  intro m
  let p := Subgroup.inclusion I.D.split.levi_le m
  have h := hf (p.val * x)
  erw [f.1.2 p x] at h
  change v ((I.D.half.toMonoidHom p : ℂ) • I.family s (I.D.split.projection p) (f.1.1 x)) = 0 at h
  rw [show I.D.split.projection p = m from I.D.split.projection_levi m, map_smul,
    smul_eq_zero, or_iff_right (I.D.half.toMonoidHom p).ne_zero] at h
  change v (((I.χ s).val m : ℂ) • I.A.representation m (f.1.1 x)) = 0 at h
  rwa [map_smul, smul_eq_zero, or_iff_right ((I.χ s).val m).ne_zero] at h

end Detects

namespace Descent
variable {s : ℂ} (T : (P₁.induced s).act.IntertwiningMap (P₀.induced s).act)
  (q : (P₁.induced s).act.IntertwiningMap (I.induced s).act) (v : I.A →ₗ[ℂ] P₀.A)
  (eval : ∀ f, (T f).1.1 1 = v ((q f).1.1 1))

include eval in
theorem atPoint (f : (P₁.induced s).Sec) (x : G) : (T f).1.1 x = v ((q f).1.1 x) := by
  have h := eval ((P₁.induced s).act x f)
  rw [T.isIntertwining, q.isIntertwining] at h
  change (T f).1.1 (1 * x) = v ((q f).1.1 (1 * x)) at h
  rwa [one_mul] at h

include eval in
/-- The quotient need only split as a linear map. Its section disappears
from the formula for the inclusion, which therefore intertwines. -/
theorem exists_embedding (onto : Function.Surjective q) (sep : Detects I v) :
    ∃ j : (I.induced s).act.IntertwiningMap (P₀.induced s).act,
      Function.Injective j ∧ j.comp q = T ∧ ∀ f x, (j f).1.1 x = v (f.1.1 x) := by
  obtain ⟨l,hl⟩ := q.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have hq (f : (I.induced s).Sec) : q (l f) = f := LinearMap.congr_fun hl f
  have he (f : (I.induced s).Sec) (x : G) : (T (l f)).1.1 x = v (f.1.1 x) := by
    rw [atPoint T q v eval, hq]
  let j : (I.induced s).act.IntertwiningMap (P₀.induced s).act :=
    { toLinearMap := T.toLinearMap.comp l
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro f
        apply Subtype.ext
        apply Subtype.ext
        funext x
        change (T (l ((I.induced s).act g f))).1.1 x = (T (l f)).1.1 (x * g)
        rw [he,he]
        rfl }
  have hj (f : (I.induced s).Sec) (x : G) : (j f).1.1 x = v (f.1.1 x) := he f x
  refine ⟨j,?_,?_,hj⟩
  · intro f f' h
    apply sub_eq_zero.mp
    apply sep.section_zero
    intro x
    rw [← hj, map_sub, h, sub_self]
    rfl
  · apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact (hj (q f) x).trans (atPoint T q v eval f x).symm

end Descent

/-- Recover the full image factorization from a test on the value at one
and a quotient onto the maximal induction at each parameter. -/
def Image.ofEvaluation (T : ∀ s, (P₁.induced s).act.IntertwiningMap (P₀.induced s).act)
    (q : ∀ s, (P₁.induced s).act.IntertwiningMap (I.induced s).act) (v : I.A →ₗ[ℂ] P₀.A)
    (onto : ∀ s, Function.Surjective (q s)) (sep : Detects I v)
    (eval : ∀ s f, (T s f).1.1 1 = v ((q s f).1.1 1)) : Image P₁ P₀ I T := by
  choose j h using fun s => Descent.exists_embedding (T s) (q s) v (eval s) (onto s) sep
  exact ⟨q,onto,j,fun s => (h s).1,fun s => (h s).2.1,v,fun s f k => (h s).2.2 f k⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.UpperSeries
