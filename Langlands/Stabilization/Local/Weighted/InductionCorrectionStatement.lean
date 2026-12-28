import Langlands.Stabilization.Local.Weighted.InducedDescent

/-! # Specialization of the determinant sum on an induction interval -/

noncomputable section
open Classical Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open GMFamily Endoscopy.Weighted Endoscopy.Weighted.LogGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

/-- MW II.1.7(9) for a common root realization of the two point charts.
The indices run over the entire Levi interval, including zero determinant terms. -/
def InductionCorrectionLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Λ : Type} [SemilatticeInf Λ]
    [OrderTop Λ] [OrderBot Λ] [Fintype Λ] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Λ → SourceSpace F} {m : Λ}
    (D : InductionInterval.{w,v} Y m E) (R : Finset E),
    let a := D.D.space ⊤
    let b := D.D.space m
    IsRootSet R → IsLeviSpace R a → (∀ k, IsLeviSpace R (D.D.space k)) →
    (∀ L ∈ leviSpaces R a, ∃ k, D.D.space k = L) →
    ∀ (p : rationalPoints (Y ⊤).G) (q : rationalPoints (Y m).G)
      (e : {r : Λ // r ≤ m} ≃ D.S.indices q)
      (c : Submodule ℝ E) (T : Finset E) (ρ τ : E → E), b ≤ c →
    (∀ β ∈ T, ∃ r : ℝ, ρ β = r • β) →
    (∀ β ∈ T, restrictedRoot a β ≠ 0 → restrictedRoot a β ∈ restrictedRoots a R) →
    (∀ β ∈ (restrictedRoots c T).erase 0, τ β.val = (projectedRho c T ρ β : E)) →
    let U := ((restrictedRoots c T).erase 0).image (fun v : c => (v : E))
    ∀ (χ : a → ((D.G ⊥).A p).T → ℤ) (ψ : b → (D.S.A q).T → ℤ)
      (z : D.Param p) (t : Torus F (D.S.A q).T), t ∈ offRootWalls R b F ψ →
    (∀ δ ∈ restrictedRoots a R, restrictedRoot b δ.val ≠ 0 →
      eval (χ δ) z = eval (ψ (restrictedRoot b δ.val)) t) →
    let f := fun x => correctionFamily a (projectedRho a T ρ) (perturbationBase a F χ x)
    let g := correctionFamily b (projectedRho b U τ) (perturbationBase b F ψ t)
    let l := 𝓝[((D.G ⊥).A p).directions] z
    (∀ᶠ x in l, ∀ k, D.rootCoeff p k x = leviCorrection R a (D.D.space k) (f x)) →
    (∀ r, D.S.coeff q t (e r) = leviCorrection R b (D.D.space r.val) g) →
    (∀ᶠ x in l, ∀ r, D.outerCoeff p r.val x = D.S.coeff q t (e r)) ∧
      ∀ r, Tendsto (D.outerCoeff p r.val) l (𝓝 (D.S.coeff q t (e r)))

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.InductionCorrectionLaws
