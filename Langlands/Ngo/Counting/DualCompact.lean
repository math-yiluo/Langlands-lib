import Langlands.Geometry.Dualizing.Sections
import Langlands.Ngo.Counting.GeometricCompact
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Compact cohomology from sections of a dualizing complex -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.Geometry.Perverse Langlands.Geometry.Dualizing
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Counting

universe u

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type u} [Field K]
  [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] (D : Family ℓ K)

/-- The dual of the graded piece represented by the unit shifted by `i`. -/
def dualCompactGroup (X : Over (Spec (.of K)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (i : ℤ) :
    ModuleCat.{u + 1} (PadicAlgCl ℓ) :=
  ModuleCat.of _ (Module.Dual (PadicAlgCl ℓ) ((gradedHom ℓ K i).obj (D.sections X)))

/-- Pullback along finite maps by transposition of the trace. -/
def dualCompactMap {Y X : Over (Spec (.of K))}
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (f : Y ⟶ X) [IsFinite f.left] (i : ℤ) :
    dualCompactGroup D X i →ₗ[PadicAlgCl ℓ] dualCompactGroup D Y i :=
  ((gradedHom ℓ K i).map (D.traceMap f)).hom.dualMap

/-- Simultaneous comparison with compactly supported cohomology on separated schemes. -/
def DualCompactComparison : Prop :=
  ∃ e : ∀ (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (i : ℤ),
      dualCompactGroup D X i ≃ₗ[PadicAlgCl ℓ] compactGroup ℓ X i,
    ∀ {Y X : Over (Spec (.of K))}
      [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
      [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
      (f : Y ⟶ X) [IsFinite f.left] (i : ℤ) v,
      e Y i (dualCompactMap D f i v) = compactMap ℓ i f (e X i v)

/-- The separated normalization of finite traces yields the comparison with
proper pullback on lower shriek of the constant unit. -/
def DualCompactStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsAlgClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] (D : Family ℓ K),
    D.Normalized → DualCompactComparison D

end Langlands.Ngo.Counting
