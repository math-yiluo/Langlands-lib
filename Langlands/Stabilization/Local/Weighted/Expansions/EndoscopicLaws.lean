import Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicCoefficient

/-! # Evaluation and summation of endoscopic coefficients -/

noncomputable section
open Classical Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z

/-- Evaluate only the distribution factor of a coefficient, keeping the
result in the ambient germ space. -/
def pairGerm {T : Type*} {l : Filter T} {V : Submodule ℂ (Germ l ℂ)}
    {Q : Type*} [AddCommGroup Q] [Module ℂ Q] (w : Module.Dual ℂ Q) :
    V ⊗[ℂ] Q →ₗ[ℂ] Germ l ℂ :=
  V.subtype ∘ₗ (TensorProduct.rid ℂ (↥V)).toLinearMap ∘ₗ w.lTensor (↥V)

namespace EndoscopicRow

variable {A : Tests.{u,v}} {W : Type w} [Group W] [TopologicalSpace W]
  {F : Type y} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {I K : Type} [Fintype I] [Fintype K]
  {p : Filter A.Index} {L : WeightedTransfer A W} {X : CoefficientTransfer p L F I K}
  {N : ℕ} (R : EndoscopicRow.{u,v,w,x,y} X N)

/-- The smaller stable coefficient paired with a functional, extended by
zero to lattice indices outside its root system. -/
def stableValue (i : R.U) (J' : Submodule ℤ (K → ℤ)) (δ : stableFibre X.p' X.s)
    (w' : Module.Dual ℂ (stableFibre X.p' X.s ⧸ stableAnn X.p' X.s (R.r' i))) :
    Germ (atOne F K) ℂ :=
  if h : J' ∈ classes (R.S' i) R.n then pairGerm w' (R.smaller i J' h δ) else 0

/-- Evaluate the stable term against the transferred functional and pull
its germ back along the isogeny. -/
def value (i : R.U) (J' : Submodule ℤ (K → ℤ)) (δ : stableFibre X.p' X.s)
    (w : Module.Dual ℂ (geometricAt A p ⧸ orbitalAnn p R.r)) : Germ (atOne F I) ℂ :=
  X.e (R.stableValue i J' δ (w.comp (X.quotient R.r (R.E i) (R.r' i) (R.square i))))

end EndoscopicRow

/-- The identity convention, uniqueness of the class over a given lattice,
and the evaluation and regrouping formulas of II.3.8–9. -/
def EndoscopicLawsStatement : Prop :=
  ∀ (A : Tests.{u,v}) (p : Filter A.Index) (F : Type y) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] (N : ℕ)
    (I : Type) [Fintype I] (W : Type w) [Group W] [TopologicalSpace W],
    (∀ (s : A.Index → A.Index →₀ ℂ) (D : StableRow.{u,v,w,x,y,z} p s F N I W)
      (J : Submodule ℤ (I → ℤ)), rhoIdentityJ D J = D.rho J) ∧
    ∀ (K : Type) [Fintype K] (L : WeightedTransfer A W) (X : CoefficientTransfer p L F I K)
      (R : EndoscopicRow.{u,v,w,x,y} X N),
      (∀ i J, (R.above i J).card ≤ 1) ∧
      (∀ i (δ : stableFibre X.p' X.s), X.quotient R.r (R.E i) (R.r' i) (R.square i)
          ((stableAnn X.p' X.s (R.r' i)).mkQ δ) = (orbitalAnn p R.r).mkQ (X.fibre δ)) ∧
      ∀ (δ : stableFibre X.p' X.s) (w : Module.Dual ℂ (geometricAt A p ⧸ orbitalAnn p R.r)),
        (∀ J, pairGerm w (rhoEndoscopicJ R J δ) =
          ∑ i, matrixEndoscopicFactor L.datum (R.E i).datum •
            ∑ J' ∈ R.above i J, R.value i J' δ w) ∧
        (∑ J ∈ classes R.S R.n, pairGerm w (rhoEndoscopicJ R J δ)) =
          ∑ i, matrixEndoscopicFactor L.datum (R.E i).datum •
            ∑ J' ∈ classes (R.S' i) R.n, R.value i J' δ w

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicLawsStatement
