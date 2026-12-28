import Langlands.Stabilization.Local.Weighted.InductionTest

/-! # Simultaneous parameter charts for an induced orbit expansion -/

noncomputable section
open Classical Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open GMFamily LocalField Endoscopy.Weighted Endoscopy.Weighted.LogGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

/-- General elements of a split torus with respect to a finite list of characters. -/
def generalParameters (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {B : Type} [Fintype B] (S : Finset (B → ℤ)) :
    Set (Torus F B) :=
  {b | ∀ α ∈ S, rootBase (residueNormalizedAbsoluteValue F) (eval α b : F) ≠ 0}

namespace InductionInterval

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Λ : Type} [SemilatticeInf Λ]
    [OrderTop Λ] [OrderBot Λ] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Y : Λ → SourceSpace F} {m : Λ}
    (D : InductionInterval.{w,v} Y m E) (p : rationalPoints (Y ⊤).G)

/-- The common projected root calculation at one pair of parameters, before
any determinant sum or specialization of its value. -/
def RootComparison [FiniteDimensional ℝ E] (q : rationalPoints (Y m).G)
    (e : {r : Λ // r ≤ m} ≃ D.S.indices q) (z : D.Param p) (t : Torus F (D.S.A q).T) : Prop :=
  let a := D.D.space ⊤
  let b := D.D.space m
  ∃ R : Finset E, IsRootSet R ∧ IsLeviSpace R a ∧ (∀ k, IsLeviSpace R (D.D.space k)) ∧
    (∀ L ∈ leviSpaces R a, ∃ k, D.D.space k = L) ∧
    ∃ (c : Submodule ℝ E) (T : Finset E) (ρ τ : E → E), b ≤ c ∧
    (∀ β ∈ T, ∃ r : ℝ, ρ β = r • β) ∧
    (∀ β ∈ T, restrictedRoot a β ≠ 0 → restrictedRoot a β ∈ restrictedRoots a R) ∧
    (∀ β ∈ (restrictedRoots c T).erase 0, τ β.val = (projectedRho c T ρ β : E)) ∧
    let U := ((restrictedRoots c T).erase 0).image (fun v : c => (v : E))
    ∃ (χ : a → ((D.G ⊥).A p).T → ℤ) (ψ : b → (D.S.A q).T → ℤ),
    t ∈ offRootWalls R b F ψ ∧
    (∀ δ ∈ restrictedRoots a R, restrictedRoot b δ.val ≠ 0 →
      eval (χ δ) z = eval (ψ (restrictedRoot b δ.val)) t) ∧
    let f := fun x => correctionFamily a (projectedRho a T ρ) (perturbationBase a F χ x)
    let g := correctionFamily b (projectedRho b U τ) (perturbationBase b F ψ t)
    (∀ᶠ x in 𝓝[((D.G ⊥).A p).directions] z,
      ∀ k, D.rootCoeff p k x = leviCorrection R a (D.D.space k) (f x)) ∧
    ∀ r, D.S.coeff q t (e r) = leviCorrection R b (D.D.space r.val) g

/-- A finite expansion with torus maps from one split center. The ordinary
and root comparisons only have to hold sufficiently near one in general position. -/
def SpecializationCharts [FiniteDimensional ℝ E] : Prop :=
  ∃ (I : Type) (_ : Fintype I) (q : I → rationalPoints (Y m).G) (z : I → ℂ),
    D.c.dualMap ((D.G ⊥).d p).val = ∑ i, z i • (D.S.d (q i)).val ∧
    ∃ (B : Type) (_ : Fintype B) (S : Finset (B → ℤ)) (j : Torus F B →ₜ* D.Param p)
      (t : ∀ i, Torus F B →ₜ* Torus F (D.S.A (q i)).T)
      (e : ∀ i, {r : Λ // r ≤ m} ≃ D.S.indices (q i)),
    (∀ α ∈ S, α ≠ 0) ∧
    (∀ i, let A := D.S.A (q i)
      ∀ α ∈ (restrictedRoots A.a A.R).erase 0, ∃ β ∈ S,
        ∀ b, eval (A.D.χ α) (t i b) = eval β b) ∧
    (∀ i, ∀ᶠ b in 𝓝[generalParameters F S] 1, D.RootComparison p (q i) (e i) (j b) (t i b)) ∧
    ∀ x : (Y ⊥).tests.Q, ∀ r : {r : Λ // r ≤ m}, ∀ᶠ b in 𝓝[generalParameters F S] 1,
      D.OrdinaryComparison p q (j b) (fun i => t i b) e r x

end InductionInterval
end Langlands.Stabilization.Local.Weighted
