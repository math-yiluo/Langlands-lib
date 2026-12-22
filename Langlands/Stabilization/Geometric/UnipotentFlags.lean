import Langlands.Stabilization.Geometric.UnipotentProducts
import Langlands.Stabilization.Geometric.UnipotentAuxiliaries

/-! # Flags of an elliptic endoscopic group and one of its Levi subgroups -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}

/-- A choice of enumeration for finite sums over a system of Levis. -/
@[instance_reducible] def OrbitalLevis.enumerate (L : OrbitalLevis A) : Fintype L.Index :=
  letI := L.finite
  Fintype.ofFinite _

attribute [local instance] OrbitalLevis.enumerate

namespace CoefficientCase

/-- One system of product terms, with stable weighted integrals at the extra places
for each proper Levi. -/
structure StableLevel (A : CoefficientCase.{u,v,w,r} F) (p : A.ζ.Part A.V)
    (S : Finset (Place F)) where
  L : OrbitalLevis A
  W : L.WeylOrders
  X : L.Level S
  Q : X.IdentityParts p
  s : ∀ i, (X.sub i).I.Stable → ℂ

namespace StableLevel

variable (R : StableLevel A p S)

/-- The residual occurrences in the full group and in its proper Levis. -/
abbrev Dist := {x : R.Q.Term // R.Q.Distinguished x}

/-- For the full group the stable integral is the unweighted one. -/
def stableIntegral (x : R.Dist) : ℂ :=
  match x.val with
  | .inl a => R.Q.integral (.inl a)
  | .inr ⟨i, a⟩ => R.s i ((R.X.sub i).factors a).2

def stableTerm (x : R.Dist) : A.D.U p :=
  (R.Q.weight R.W x.val * R.Q.coeff x.val * R.stableIntegral x) • R.Q.image x.val

def stableVector : A.D.U p := ∑ x, R.stableTerm x

theorem map_stableVector {E : Type t} [AddCommGroup E] [Module ℂ E]
    (P : A.D.U p →ₗ[ℂ] E) (c : ℂ) :
    (∑ x : R.Dist, (c * R.Q.weight R.W x.val * R.Q.coeff x.val * R.stableIntegral x) •
      P (R.Q.image x.val)) = c • P R.stableVector := by
  rw [stableVector, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [stableTerm, map_smul, ← mul_smul, mul_assoc]

/-- The distinguished overgroup occurs only in the quasi-split case. -/
abbrev SelfTerm := { _x : R.Dist // A.G.toMultipleGroup.IsQuasiSplit }

def contribution : A.D.U p := ∑ x : R.SelfTerm, R.stableTerm x.val

theorem contribution_eq (h : A.G.toMultipleGroup.IsQuasiSplit) :
    R.contribution = R.stableVector := by
  symm
  exact Finset.sum_subtype Finset.univ (fun _ => iff_of_true (Finset.mem_univ _) h) R.stableTerm

theorem contribution_eq_zero (h : ¬ A.G.toMultipleGroup.IsQuasiSplit) :
    R.contribution = 0 := by
  apply Finset.sum_eq_zero
  exact fun x _ => (h x.property).elim

end StableLevel

namespace IdentityAuxiliaries

variable (H : A.IdentityAuxiliaries p) (R : StableLevel A p S)
    (K : ∀ e, StableLevel (H.aux e) (H.q e) S)

/-- Each proper endoscopic representative contributes the distinguished terms of
its own expansion. The last summand is the original group when quasi-split. -/
abbrev Flag := (Σ e, (K e).Dist) ⊕ R.SelfTerm

def flagWeight : H.Flag R K → ℂ
  | .inl ⟨e, x⟩ => (A.C.proper.aux e).weight * (K e).Q.weight (K e).W x.val
  | .inr x => R.Q.weight R.W x.val.val

def flagCoeff : H.Flag R K → ℂ
  | .inl ⟨e, x⟩ => (K e).Q.coeff x.val
  | .inr x => R.Q.coeff x.val.val

def flagIntegral : H.Flag R K → ℂ
  | .inl ⟨e, x⟩ => (K e).stableIntegral x
  | .inr x => R.stableIntegral x.val

def flagImage : H.Flag R K → A.D.U p
  | .inl ⟨e, x⟩ => (A.C.proper.aux e).project p (H.q e) ((K e).Q.image x.val)
  | .inr x => R.Q.image x.val.val

set_option maxHeartbeats 480000 in
/-- Only the proper representatives require the residual identity as input. -/
theorem sum_flags [Fintype A.C.proper.reps.Index]
    (hsmall : ∀ e, H.residual e = (K e).stableVector) :
    (∑ y : H.Flag R K, (H.flagWeight R K y * H.flagCoeff R K y * H.flagIntegral R K y) •
      H.flagImage R K y) = A.C.properSum elliptic p + R.contribution := by
  rw [H.properSum_eq_project, Fintype.sum_sum_type, Fintype.sum_sigma]
  refine congrArg₂ (· + ·) ?_ rfl
  apply Finset.sum_congr rfl
  intro e _
  rw [hsmall e]
  exact (K e).map_stableVector ((A.C.proper.aux e).project p (H.q e))
    (A.C.proper.aux e).weight

end IdentityAuxiliaries
end CoefficientCase
end Langlands.Stabilization.Geometric
