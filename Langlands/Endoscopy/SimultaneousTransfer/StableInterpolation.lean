import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.Endoscopy.SimultaneousTransfer.StablePeak
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.Endoscopy.SimultaneousTransfer.TransitionClass

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v
variable {F : Type u} [Field F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {φ : J ≅ J} (E : Auxiliary θ φ) {I : Type v}

/-- Equivalence of indices up to a rational central translate and geometric conjugacy. -/
def Auxiliary.rowSetoid (d : I → Regular φ) : Setoid I where
  r i j := ∃ c, geometricConjugate φ (E.includeCenter c * (d i).val) (d j).val
  iseqv := by
    constructor
    · intro i
      refine ⟨1, ?_⟩
      rw [map_one, one_mul]
      exact ⟨1, twistedSpace_conj_one _ _⟩
    · rintro i j ⟨c, hc⟩
      refine ⟨c⁻¹, ?_⟩
      simpa only [map_inv, inv_mul_cancel_left] using hc.symm.translate E c⁻¹
    · rintro i j k ⟨c, hc⟩ ⟨z, hz⟩
      refine ⟨z * c, ?_⟩
      rw [map_mul, mul_assoc]
      exact (hc.translate E z).trans hz

namespace Stable
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine H.X.left] [IsAffine J.X.left] [LocallyOfFiniteType H.X.hom]
  {E} (S : Stable E)

private theorem related_of_collision {d : I → Regular φ} {i j : I} {p q : Regular φ}
    (hp : p ∈ (S.representatives (d i)).reps)
    (hq : q ∈ (S.representatives (d j)).reps)
    (x : rationalPoints H) (hx : (rationalTwist θ).conj x (E.project q.val) = E.project p.val) :
    (E.rowSetoid d).r j i := by
  obtain ⟨y, rfl⟩ := S.action.surjective x
  let r := (rationalTwist φ).conj y q.val
  have hr : E.project r = E.project p.val := by
    rw [← hx, ← S.action.projects, S.action.lifted]
  have hker : p.val * r⁻¹ ∈ E.project.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hr, mul_inv_cancel]
  rw [S.action.kernel] at hker
  obtain ⟨c, hc⟩ := hker
  refine ⟨c, ?_⟩
  have e : E.includeCenter c * r = p.val := by rw [hc, inv_mul_cancel_right]
  have h := (geometricConjugate_conj ((S.representatives (d j)).stable q hq) y).translate E c
  rw [show E.includeCenter c * (rationalTwist φ).conj y q.val = p.val from e] at h
  exact h.trans ((S.representatives (d i)).stable p hp).symm

variable [CharZero F] [IsAffineHom H.X.hom]

/-- One representative per equivalence class of indices suffices. -/
theorem separated_of_regular (d : I → Regular φ)
    (reg : ∀ i, Nonempty (RegularModel θ (E.project (d i).val)))
    (inj : ∀ i j, (E.rowSetoid d).r i j → i = j) :
    ∃ p : I → Regular φ, S.Separated d p := by
  have pick (i : I) : ∃ p, p ∈ (S.representatives (d i)).reps := by
    obtain ⟨p, hp, _⟩ := (S.representatives (d i)).covers (d i).val
      ⟨1, twistedSpace_conj_one _ _⟩
    exact ⟨p, hp⟩
  choose p hp using pick
  refine ⟨p, hp, ?_, fun i => E.discriminant_ne_zero (p i)⟩
  intro i j q hq x hx
  obtain rfl := inj j i (S.related_of_collision (d := d) (i := i) (j := j) (hp i) hq x hx)
  obtain ⟨m⟩ := reg j
  have := m.commutative
  have fix := fun w => E.fixes_of_project_fixes (d j).val (d j).property.some.semisimple
    m.i m.represents w
  obtain ⟨y, rfl⟩ := S.action.surjective x
  have he := eq_of_project_eq E fix
    (geometricConjugate_conj ((S.representatives (d j)).stable q hq) y)
    ((S.representatives (d j)).stable (p j) (hp j)) (by
      rw [← S.action.lifted, S.action.projects, hx])
  exact ⟨rfl, (S.representatives (d j)).unique q hq (p j) (hp j) y he,
    (S.action.lifted y q.val).trans he⟩

variable [LocallyOfFiniteType J.X.hom]

theorem interpolate_regular (coh : S.Coherent) (s : S.Converges) [Finite I]
    (d : I → Regular φ) (reg : ∀ i, Nonempty (RegularModel θ (E.project (d i).val)))
    (b : I → ℂ)
    (cov : ∀ i j c, geometricConjugate φ (E.includeCenter c * (d i).val) (d j).val →
      b j = ((S.χ c)⁻¹ : ℂˣ).val * b i) :
    ∃ g : E.testSpace S.χ, ∀ i, (S.tests s).orbital (d i) g = b i := by
  classical
  let Q := Quotient (E.rowSetoid d)
  let a : Q → I := Quotient.out
  let : Fintype Q := Fintype.ofFinite Q
  obtain ⟨p, hp⟩ := S.separated_of_regular (d ∘ a) (fun j => reg (a j)) (by
    intro i j h
    have he : Quotient.mk (E.rowSetoid d) (a i) = Quotient.mk (E.rowSetoid d) (a j) :=
      Quotient.sound h
    exact (Quotient.out_eq i).symm.trans (he.trans (Quotient.out_eq j)))
  obtain ⟨g, _, hg⟩ := S.interpolate s (d ∘ a) p hp isOpen_univ
    (fun _ => Set.mem_univ _) (b ∘ a)
  refine ⟨g, fun i => ?_⟩
  let j : Q := Quotient.mk (E.rowSetoid d) i
  have eq : (E.rowSetoid d).r (a j) i := Quotient.exact (Quotient.out_eq j)
  obtain ⟨c, hc⟩ := eq
  have he : (S.tests s).orbital (d i) g =
      ((S.χ c)⁻¹ : ℂˣ).val * (S.tests s).orbital (d (a j)) g :=
    DFunLike.congr_fun (stableCovariance H J θ φ E S coh s (d (a j)) (d i) c hc
      (S.representatives _) (S.representatives _)) g
  exact he.trans ((congrArg (((S.χ c)⁻¹ : ℂˣ).val * ·) (hg j)).trans (cov _ _ _ hc).symm)

theorem interpolate_regular_iff (coh : S.Coherent) (s : S.Converges) [Finite I]
    (d : I → Regular φ) (reg : ∀ i, Nonempty (RegularModel θ (E.project (d i).val)))
    (b : I → ℂ) :
    (∃ g : E.testSpace S.χ, ∀ i, (S.tests s).orbital (d i) g = b i) ↔
      ∀ i j c, geometricConjugate φ (E.includeCenter c * (d i).val) (d j).val →
        b j = ((S.χ c)⁻¹ : ℂˣ).val * b i := by
  refine ⟨?_, S.interpolate_regular coh s d reg b⟩
  rintro ⟨g, hg⟩ i j c hc
  rw [← hg i, ← hg j]
  exact DFunLike.congr_fun (stableCovariance H J θ φ E S coh s (d i) (d j) c hc
    (S.representatives _) (S.representatives _)) g

end Stable
end Langlands.Endoscopy.SimultaneousTransfer
