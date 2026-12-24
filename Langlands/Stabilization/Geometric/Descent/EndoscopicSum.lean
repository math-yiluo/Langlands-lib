import Langlands.Stabilization.Geometric.Descent.MeasuredSystem
import Langlands.Stabilization.Geometric.Descent.CoefficientCases

/-! # Endoscopic coefficients in the rational descent sum -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {U : GeometricTests ζ S} {D : DistributionBasis ζ S U}

/-- Extend the comparison from extended elliptic unipotent indices to the
entire unipotent basis, using the two support conclusions of the recursion. -/
theorem CoefficientFamilies.eqOn_unipotent (C : CoefficientFamilies.{u,v,w,r} D)
    (hr : CoefficientRecursionStatement.{u,v,w,r}) (hi : C.EllipticInputs)
    (hu : ∀ a ∈ C.ΓEell, a ∈ D.Γunip → D.admissibleΓ a → C.aEndEll a = C.aEll a) :
    Set.EqOn C.aEndEll C.aEll D.Γunip := by
  intro a ha
  obtain ⟨hsub, hs⟩ := (hr C).2.2.2.2.2
  by_cases he : a ∈ C.ΓEell
  · exact hu a he ha (D.admissibleΓ_of_identity a ((D.mem_Γunip_iff_part a).mp ha))
  have hend : C.aEndEll a = 0 := by_contra fun h => he ((hs hi).2 a h)
  have hinv : C.aEll a = 0 := by_contra fun h => he (hsub (hi.1 a h).1)
  exact hend.trans hinv.symm

namespace Descent

variable {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G}

namespace InvariantTerm

variable (Y : InvariantTerm.{u,v,w,r} A e)

/-- The inner sum in (2.8), with the rational component denominator. -/
def endoscopicValue : ℂ :=
  Y.d.normalizedRationalOrbit (q.index Y.i) Y.image Y.compatible Y.C.aEndEll Y.coordinate

theorem endoscopicValue_eq (a : ↥(Y.D.ΓunipAt (Y.H.indices S Y.l)))
    (ha : A.invariant e = Y.R.ordinary a) :
    Y.endoscopicValue =
      Y.d.normalizedRationalOrbit (q.index Y.i) Y.image Y.compatible Y.C.aEndEll a :=
  Y.d.normalizedRationalOrbit_eq _ _ Y.compatible Y.C.aEndEll
    ((Y.R.ordinary_eq_iff Y.compatible _ _).mp (Y.jordan.symm.trans ha))

theorem endoscopicValue_of_connected
    (hc : ConnectedSpace (fullCentralizer (Q.component (q.index Y.i)).reductive Y.image).group.X.left)
    (a : ↥(Y.D.ΓunipAt (Y.H.indices S Y.l))) (ha : A.invariant e = Y.R.ordinary a) :
    Y.endoscopicValue = Y.C.aEndEll a.val := by
  rw [Y.endoscopicValue_eq a ha]
  exact Y.d.normalizedRationalOrbit_of_connected _ _ Y.compatible
    (q.quotientAt_eq S Y.i Y.s) hc _ a

theorem endoscopicValue_eq_value (hu : Set.EqOn Y.C.aEndEll Y.C.aEll Y.D.Γunip) :
    Y.endoscopicValue = Y.value := by
  unfold endoscopicValue value LocalDescendant.normalizedRationalOrbit LocalDescendant.invariantOrbitSum
  exact congrArg (_ * ·) (Finset.sum_congr rfl (fun b _ => hu (Y.D.ΓunipAt_subset _ b.property)))

end InvariantTerm

namespace InvariantSum

variable (Y : InvariantSum.{u,v,w,r} A e K)

/-- Only rational classes with nonzero quotient indicator require slice data. -/
def endoscopicInner (d : RationalFibre q (A.semisimple e)) : ℂ :=
  if h : Y.weight d ≠ 0 then (Y.term d h).endoscopicValue else 0

def endoscopicValue : ℂ :=
  rationalDescentSum q (A.semisimple e) Y.levels Y.rep Y.endoscopicInner

theorem endoscopicInner_eq_inner
    (hu : ∀ d h, let B := Y.term d h; Set.EqOn B.C.aEndEll B.C.aEll B.D.Γunip) :
    Y.endoscopicInner = Y.inner := by
  funext d
  unfold endoscopicInner inner
  split_ifs with h
  · exact (Y.term d h).endoscopicValue_eq_value (hu d h)
  · rfl

end InvariantSum
end Descent
end Langlands.Stabilization.Geometric
