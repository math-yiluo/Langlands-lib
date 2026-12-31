import Langlands.Endoscopy.GeometricTransfer.KProblemRows

/-! # Stable restriction for real targets and the empty matching locus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.RealStable
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean ArchIntegrals
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

variable (Y Z : RealStable)

/-- Closedness on the full set of regular indices, invariant under rescaling
individual orbital forms by nonzero constants. -/
def ClosedZeros : Prop :=
  ∀ g : (aux Z.S Z.W).tests, IsClosed {p : Regular Z.φ | stable Z.S Z.W Z.k Z.T p g = 0}

theorem closedZeros_of_continuous (h : ∀ g, Continuous (fun p => stable Z.S Z.W Z.k Z.T p g)) :
    Z.ClosedZeros := fun g => isClosed_eq (h g) continuous_const

theorem eq_of_dense (hz : Z.ClosedZeros) {s : Set (Regular Z.φ)} (hd : Dense s) {x y : Z.SI}
    (h : ∀ p ∈ s, Z.orbital.tests.eval p x = Z.orbital.tests.eval p y) : x = y := by
  obtain ⟨f, rfl⟩ := Z.orbital.proj_surjective x
  obtain ⟨g, rfl⟩ := Z.orbital.proj_surjective y
  change Z.orbital.tests.classOf f = Z.orbital.tests.classOf g
  rw [← LinearMap.sub_mem_ker_iff, Z.orbital.tests.ker_classOf]
  have he : s ⊆ {p | stable Z.S Z.W Z.k Z.T p (f - g) = 0} := by
    intro p hp
    change stable Z.S Z.W Z.k Z.T p (f - g) = 0
    rw [map_sub, sub_eq_zero]
    exact h p hp
  exact (Submodule.mem_iInf _).mpr fun p => closure_minimal he (hz _) (hd p)

variable [IsAffineHom Y.J.X.hom] [IsAffineHom Z.J.X.hom]
  (Q : AuxiliaryParabolic Y.E Z.E)

/-- A common pair uses only the stable orbit comparison and the two lifted points. -/
def Linked (q : Regular Y.φ) (p : Regular Z.φ) : Prop :=
  Q.chart.j p.val = q.val ∧ StableComparison (Y := Y.smooth) (Z := Z.smooth) Q q p

def common : Set (Regular Z.φ) := {p | ∃ q, Linked Y Z Q q p}

/-- Data of the stable test integral, independent of the existence of any source Levi. -/
structure LeviTerm where
  A : AuxTerm Q Y.S Z.S Y.W Z.W
  iwasawa : Q.chart.Iwasawa Y.S.dg Z.S.dg
  coherent : Y.S.Coherent

namespace LeviTerm
variable {Y Z Q} (D : LeviTerm Y Z Q)

/-- Use the continuous test map for auxiliary tests with compact projected support. -/
def raw : Y.orbital.tests.Test →L[ℂ] Z.orbital.tests.Test := by
  let _ : FiniteDimensional ℝ Y.W := Y.smooth.J.dim
  let _ : FiniteDimensional ℝ Z.W := Z.smooth.J.dim
  exact D.A.raw

theorem evaluation {q : Regular Y.φ} {p : Regular Z.φ} (h : Linked Y Z Q q p)
    (g : Y.orbital.tests.Test) :
    Z.orbital.tests.orbital p (D.raw g) = Y.orbital.tests.orbital q g :=
  StableComparison.evaluation (Y := Y.smooth) (Z := Z.smooth) D.A D.iwasawa D.coherent
    Y.k Z.k Y.T Z.T h.1 h.2 g

/-- Restriction in the given stable coordinates. The dense locus may omit all rows
where the ambient and Levi stable representatives fail to compare. -/
def restrict (hd : Dense (common Y Z Q)) (hz : Z.ClosedZeros) : Y.SI →L[ℂ] Z.SI :=
  Y.orbital.tests.kernel.liftQL (Z.orbital.proj.comp D.raw) (by
    intro f hf
    apply Z.eq_of_dense hz hd
    rintro p ⟨q, h⟩
    rw [map_zero]
    exact (D.evaluation h f).trans ((Submodule.mem_iInf _).mp hf q))

theorem restrict_proj (hd : Dense (common Y Z Q)) (hz : Z.ClosedZeros) (g : Y.orbital.tests.Test) :
    D.restrict hd hz (Y.orbital.proj g) = Z.orbital.proj (D.raw g) := rfl

theorem restrict_eval (hd : Dense (common Y Z Q)) (hz : Z.ClosedZeros)
    {q : Regular Y.φ} {p : Regular Z.φ} (h : Linked Y Z Q q p) (g : Y.SI) :
    Z.orbital.tests.eval p (D.restrict hd hz g) = Y.orbital.tests.eval q g := by
  obtain ⟨f, rfl⟩ := Y.orbital.proj_surjective g
  exact D.evaluation h f

end LeviTerm

variable {K : MW.KSpace} {C : KOrbital.Data K} (R : ∀ i, (C i).Rows Y.E)

/-- Stable rows with an ambient regular lift having no rational norm in any component. -/
def emptyRows (C : KOrbital.Data K) (R : ∀ i, (C i).Rows Y.E) : Set (Regular Z.φ) :=
  {p | ∃ q : KOrbital.regular C R, Linked Y Z Q q.val p ∧
    ∀ i, (C i).emptyLocus Y (R i) ⟨q.val, q.property i⟩}

variable {Y Z Q R}

theorem dense_of_emptyRows (hd : Dense (emptyRows Y Z Q C R)) : Dense (common Y Z Q) := by
  apply hd.mono
  rintro p ⟨q, h, _⟩
  exact ⟨q.val, h⟩

/-- Vanishing after stable restriction, the condition for an irrelevant Levi. -/
theorem LeviTerm.irrelevant (D : LeviTerm Y Z Q) (hd : Dense (emptyRows Y Z Q C R))
    (hz : Z.ClosedZeros) (L : KOrbital.I C →ₗ[ℂ] Y.SI)
    (ht : (KOrbital.matching C Y.S Y.W Y.k Y.T R).IsTransfer L) (x : KOrbital.I C) :
    D.restrict (dense_of_emptyRows hd) hz (L x) = 0 := by
  obtain ⟨f, rfl⟩ := (KOrbital.invariant C).proj_surjective x
  apply Z.eq_of_dense hz hd
  rintro p ⟨q, h, he⟩
  rw [D.restrict_eval _ _ h, map_zero]
  refine (ht f q).trans ((KOrbital.row Y.S Y.W Y.k Y.T C R q f).trans ?_)
  exact Finset.sum_eq_zero fun i _ => (C i).contribution_zero Y (R i) _ (he i) _

end Langlands.Endoscopy.GeometricTransfer.RealStable
