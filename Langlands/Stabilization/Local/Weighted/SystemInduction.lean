import Langlands.Stabilization.Local.Weighted.ScaledInduction
import Langlands.Stabilization.Local.Weighted.ScaledSpecializationStatement

/-! # Two parameter charts for induction with a system -/

noncomputable section
open Classical Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open GMFamily Endoscopy.Weighted Endoscopy.Weighted.LogGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

namespace ScaledInterval

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Λ : Type} [SemilatticeInf Λ]
    [OrderTop Λ] [OrderBot Λ] [Fintype Λ] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Λ → SourceSpace F} {m : Λ}
    {D : InductionInterval.{w,v} Y m E} (S : ScaledInterval D)
    (K : SystemIntervals.{w,v} (fun i : Set.Iic m => Y i.val) E)

/-- The scaled roots on a term of the induced orbit expansion. -/
def ProjectedRoots (p : rationalPoints (Y ⊤).G) (q : rationalPoints (Y m).G) : Prop :=
  ∃ c : Submodule ℝ E, D.D.space m ≤ c ∧
    K.T q = ((restrictedRoots c (S.T p)).erase 0).image (fun α : c => (α : E)) ∧
    ∀ α ∈ (restrictedRoots c (S.T p)).erase 0,
      K.ρ q α.val = (projectedRho c (S.T p) (S.ρ p) α : E)

/-- A finite induced orbit expansion, with ordinary orbital comparison
on its translated terms and restriction of the rational characters. -/
def UpperChart : Prop :=
  K.Compatible ∧ K.R = S.R ∧ (∀ r : Set.Iic m, K.space r = D.D.space r.val) ∧
  (∀ q, K.g.d q = D.S.d q) ∧
  ∀ p, ∃ (I : Type) (_ : Fintype I) (q : I → rationalPoints (Y m).G) (z : I → ℂ),
    D.c.dualMap ((D.G ⊥).d p).val = ∑ i, z i • (D.S.d (q i)).val ∧
    (∀ i, S.ProjectedRoots K p (q i)) ∧
    ∃ (B : Type) (l : Filter B) (_ : l.NeBot) (j : B → D.Param p)
      (t : ∀ i, B → (K.D ⊥).Param (q i)) (u : ∀ i, B → Torus F (D.S.A (q i)).T)
      (e : ∀ i, {r : Λ // r ≤ m} ≃ D.S.indices (q i)),
    Tendsto j l (𝓝 1) ∧ (∀ i, Tendsto (t i) l (K.g.approach (q i))) ∧
    (∀ i, ∀ β ∈ S.T p, restrictedRoot K.a β ≠ 0 →
      CharacterRestriction l j (t i) (S.χ p (restrictedRoot (D.D.space ⊤) β))
        (K.χ (q i) (restrictedRoot K.a β))) ∧
    ∀ x : (Y ⊥).tests.Q, ∀ r : {r : Λ // r ≤ m}, ∀ᶠ b in l,
      D.OrdinaryComparison p q (j b) (fun i => u i b) e r x ∧
      ∀ i, K.levels (q i) x (t i b) (D.D.space r.val) =
        ((D.S.B (q i)).ambient (e i r)).row
          ((D.S.B (q i)).translated (e i r) (u i b)) x

end ScaledInterval
end Langlands.Stabilization.Local.Weighted
