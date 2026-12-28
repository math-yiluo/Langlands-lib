import Langlands.Stabilization.Local.Weighted.GeometricSystem
import Langlands.Stabilization.Local.Weighted.ScaledCorrectionStatement

/-! # The direct perturbation sum for scaled induction -/

noncomputable section
open Classical Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open GMFamily Endoscopy.Weighted Endoscopy.Weighted.LogGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Λ : Type} [SemilatticeInf Λ] [OrderTop Λ] [OrderBot Λ]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Y : Λ → SourceSpace F} {m : Λ}

/-- A system on the common ambient chart for the induction lemma.
The translated rows and the constant terms are those of `D`. -/
structure ScaledInterval (D : InductionInterval.{w,v} Y m E) where
  R : Finset E
  T : rationalPoints (Y ⊤).G → Finset E
  ρ : rationalPoints (Y ⊤).G → E → E
  χ : ∀ p, D.D.space ⊤ → ((D.G ⊥).A p).T → ℚ

namespace ScaledInterval

variable {D : InductionInterval.{w,v} Y m E} (S : ScaledInterval D)
    (p : rationalPoints (Y ⊤).G)
    [FiniteDimensional ℝ E] [CharZero F]

def family (t : D.Param p) :=
  twistedCorrectionB (D.D.space ⊤) F (S.T p) (S.ρ p) (S.χ p) t

def coeff (k : Λ) (t : D.Param p) : ℂ :=
  leviCorrection S.R (D.D.space ⊤) (D.D.space k) (S.family p t)

def Valid : Prop :=
  IsRootSet S.R ∧ IsLeviSpace S.R (D.D.space ⊤) ∧ (∀ k, IsLeviSpace S.R (D.D.space k)) ∧
  (∀ K ∈ leviSpaces S.R (D.D.space ⊤), ∃ k, D.D.space k = K) ∧
  ∀ p, SupportedRays S.R (D.D.space ⊤) (S.T p) ∧
    ∀ β ∈ S.T p, ∃ s : ℝ, S.ρ p β = s • β

variable [Fintype Λ]

/-- Induction of the scaled family to the split component of the inducing Levi. -/
def induced (r : Λ) (t : D.Param p) : ℂ :=
  let V := S.R.filter fun β => restrictedRoot (D.D.space r) β = 0
  familyZeroValue V (D.D.space m) (inducedFamily V (D.D.space m) (D.D.space ⊤) (S.family p t))

def phi (x : (Y ⊥).tests.Q) (t : D.Param p) : ℂ :=
  ∑ r : {r : Λ // r ≤ m}, S.induced p r.val t * D.level p ⊥ r.val x t

/-- The row for the ambient Levi of index `l` has the interval `[l,⊤]`.
Require a chart comparison for individual coefficients, scales and levels. -/
def LowerChart (l : Λ) (H : SystemIntervals.{w,v} (fun i : Set.Ici l => Y i.val) E) : Prop :=
  H.Compatible ∧ (∀ k : Set.Ici l, H.space k = D.D.space k.val) ∧
  ∀ p, H.g.d p = (D.G ⊥).d p ∧
    ∃ (u : D.Param p → (H.D ⊥).Param p) (C : ℝ),
      Tendsto u ((D.G ⊥).approach p) (H.g.approach p) ∧ 0 < C ∧
      ∀ᶠ t in (D.G ⊥).approach p, H.g.r p (u t) ≤ C * (D.G ⊥).r p t ∧
        ∀ k, l ≤ k →
          S.coeff p k t = leviCorrection H.R H.a (D.D.space k)
            (twistedCorrectionB H.a F (H.T p) (H.ρ p) (H.χ p) (u t)) ∧
          ∀ x, D.level p l k x t = H.levels p (D.ct l x) (u t) (D.D.space k)

end ScaledInterval
end Langlands.Stabilization.Local.Weighted
