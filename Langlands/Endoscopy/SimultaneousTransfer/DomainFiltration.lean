import Langlands.Endoscopy.SimultaneousTransfer.DomainCuspidal
import Langlands.Endoscopy.SimultaneousTransfer.ProjectionInjective

/-! # Detecting the degree of a transferable class by generic proper rows -/
noncomputable section
universe u w
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {Z : LocalFamily.{u,w} F} (A : Z.Grading) (R : RowLaws.{u}) (C : Z.Compatible)

namespace Grading

abbrev AtDegree (n : ℕ) := {p // p ∈ A.reps ∧ A.degree p = n}

/-- The constant-term filtration restricted to classes admitting elliptic matches. -/
def sourceBelow (n : ℕ) (x : Z.transferDomain) : Prop :=
  ∀ p, n ≤ A.degree p → (Z.sourceLevi p).constant R.toDescentLaws x.val = 0

/-- Vanishing of proper coordinates from degree `n` upwards. -/
def targetBelow (n : ℕ) (y : (Z.diagram R.toDescentLaws).simultaneous) : Prop :=
  ∀ p i, Z.label i = some p → n ≤ A.degree p → y.val i = 0

/-- Leading constant terms lie in the prescribed subspaces and detect a drop of degree. -/
structure SourceSeparation : Prop where
  leading : ∀ n x, A.sourceBelow R (n+1) x → ∀ p : A.AtDegree n,
    (Z.sourceLevi p.val).constant R.toDescentLaws x.val ∈ A.cusp p.val
  detect : ∀ n x, A.sourceBelow R (n+1) x →
    (∀ p : A.AtDegree n, (Z.sourceLevi p.val).constant R.toDescentLaws x.val = 0) →
    A.sourceBelow R n x

/-- Detection in each proper cuspidal space using row equations on dense open subsets. -/
def GenericDetection : Prop :=
  ∀ p ∈ A.reps, ∀ a ∈ A.cusp p,
    (∀ i (hi : Z.label i = some p), (Z.lower p i hi).GenericSolution a 0) → a = 0

theorem targetBelow_of_sourceBelow {n : ℕ} {x : Z.transferDomain} (hx : A.sourceBelow R n x) :
    A.targetBelow R n (Z.domainTransfer R C x) :=
  fun p i hi hn => Z.domainTransfer_zero_of_constant R C p i hi (hx p hn)

/-- One degree of detection uses no lifting hypotheses. -/
theorem sourceBelow_step (hs : A.SourceSeparation R) (hd : A.GenericDetection)
    {n : ℕ} {x : Z.transferDomain} (hx : A.sourceBelow R (n+1) x)
    (hy : A.targetBelow R n (Z.domainTransfer R C x)) : A.sourceBelow R n x := by
  apply hs.detect n x hx
  intro p
  apply hd p.val p.property.1 _ (hs.leading n x hx p)
  intro i hi
  have h := Z.simultaneous_generic R C (t := Z.domainTransfer R C x)
    (Z.domainTransfer_solves R C x) p.val i hi
  rw [hy p.val i hi p.property.2.ge] at h
  exact h

/-- The pullback of every target filtration step is exactly the source step. -/
theorem targetBelow_iff (hs : A.SourceSeparation R) (hd : A.GenericDetection)
    (n : ℕ) (x : Z.transferDomain) :
    A.targetBelow R n (Z.domainTransfer R C x) ↔ A.sourceBelow R n x := by
  refine ⟨fun hy => ?_, A.targetBelow_of_sourceBelow R C⟩
  obtain ⟨N, hN⟩ := A.bounded
  have go (k m : ℕ) (hm : N ≤ m + k) (hn : n ≤ m) : A.sourceBelow R m x := by
    induction k generalizing m with
    | zero =>
      intro p hp
      exact False.elim ((hN p).not_ge (le_trans (by simpa using hm) hp))
    | succ k ih =>
      apply A.sourceBelow_step R C hs hd (ih (m+1) (by omega) (by omega))
      exact fun p i hi hp => hy p i hi (hn.trans hp)
  exact go N n (by omega) le_rfl

/-- Elliptic inversion on cuspidal classes now detects the full kernel on the domain. -/
theorem domainProjection_injective (hs : A.SourceSeparation R) (hd : A.GenericDetection)
    (inv : (Z.diagram R.toDescentLaws).EllipticInversion (Z.rows R.toDescentLaws)) :
    Function.Injective (Z.domainProjection R C) := by
  intro x y hxy
  have hz : Z.domainProjection R C (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have he : Z.domainTransfer R C (x - y) = 0 :=
    projectionInjective _ (Z.covers _) (hz.trans (map_zero _).symm)
  have hb : A.targetBelow R 0 (Z.domainTransfer R C (x - y)) := by
    rw [he]
    exact fun _ _ _ _ => rfl
  have h := (A.targetBelow_iff R C hs hd 0 _).mp hb
  apply sub_eq_zero.mp
  apply Z.domainCusp_detect R C inv _ hz
  exact Submodule.mem_comap.mpr ((Submodule.mem_iInf _).mpr fun p =>
    LinearMap.mem_ker.mpr (h p (Nat.zero_le _)))

end Grading
end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
