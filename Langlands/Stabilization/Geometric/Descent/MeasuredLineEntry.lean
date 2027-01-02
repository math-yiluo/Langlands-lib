import Langlands.Stabilization.Geometric.Descent.InnerSlice
import Langlands.Stabilization.Geometric.Descent.MeasuredComponentSum
import Langlands.Stabilization.Geometric.Descent.UnipotentDatumFibres

/-! # Measured transfer at a single ordinary unipotent coordinate -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

universe s t

namespace Langlands.Stabilization.Geometric.Descent.MeasuredOrbit

open Parameter UnipotentSource

variable {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {a : χ.OrbitalClass S}
    {d : RationalFibre q (A.semisimple (A.orbital a))} {p : RationalFibre.BoundedRep K d}
    (X : MeasuredOrbit.{0,0,0,0} p)

/-- The ordinary descendant coordinate and its ratio of orbital measures. -/
structure Line (e : A.Γ) where
  index : ↥(X.D.ΓunipAt (X.H.indices S X.l))
  scale : ℂˣ
  jordan : X.R.ordinary index = (scale : ℂ) • A.invariant e

theorem line_of_orbital (he : e ∈ A.Γorb)
    (hs : A.semisimple e = A.semisimple (A.orbital a)) : Nonempty (X.Line e) := by
  obtain ⟨z,b,hb⟩ := X.exists_line e he hs
  exact ⟨⟨b,z,hb⟩⟩

theorem atLabel_of_no_line (h : ¬ Nonempty (X.Line e)) (f : X.D.Γ → ℂ) :
    X.atLabel e f = 0 := by
  apply X.R.lineOrbitSum_zero
  rintro z ⟨b,hb⟩
  exact h ⟨⟨b,z,hb⟩⟩

namespace Line

variable {X} (L : X.Line e) (hQ : Q.toMultipleGroup.SimplyConnectedDerived)

include hQ in
theorem unique (L' : X.Line e) : L = L' := by
  rcases L with ⟨b,z,hb⟩
  rcases L' with ⟨b',z',hb'⟩
  have hc := (X.R.compatible_iff_of_subsingleton (p.components hQ)).mpr X.measured.inner
  obtain rfl : z = z' := X.R.line_unique hc (f := A.invariant e) ⟨b,hb⟩ ⟨b',hb'⟩
  obtain rfl : b = b' := X.R.injective_of_subsingleton (p.components hQ) (hb.trans hb'.symm)
  rfl

include hQ in
/-- The original scale remains after cancellation of the normalization
of the descendant basis. -/
theorem evaluate (f : X.D.Γ → ℂ) : X.atLabel e f = (L.scale : ℂ) * f L.index.val := by
  let x := rationalPoints.map (q.map p.i) p.s
  have hsem := p.semisimple.map (D := Q.component (q.index p.i)) (q.map p.i)
  have hconn := ((semisimpleCentralizer F _ (Q.component (q.index p.i)).reductive x
    (((Q.component (q.index p.i)).semisimple_iff _).mp hsem)).2 (hQ _)).connectedSpace
  obtain ⟨s, _, _, hc, hs, _⟩ := X.measured.normalize
  have he : (X.R.rescaleDescendant hs).ordinary L.index =
      ((s L.index.val * L.scale : ℂˣ) : ℂ) • A.invariant e := by
    rw [X.R.rescaleDescendant_apply hs, L.jordan, smul_smul, Units.val_mul]
  let g : X.D.Γ → ℂ := fun i => ((s i)⁻¹ : ℂˣ).val * f i
  unfold atLabel
  rw [JordanSlice.GermTransport.lineOrbitSum_eq hs hc he _ _ f g (fun _ => rfl),
    (X.E.localDescendant S).normalizedRationalOrbit_of_connected _ _ hc
      (q.quotientAt_eq S p.i p.s) hconn]
  unfold g
  rw [← mul_assoc, ← Units.val_mul, mul_right_comm, mul_inv_cancel, one_mul]

variable {P : CoefficientSystem.{0,0,0,0} F} {W : P.Resolved} {h : X.problem ∈ W.cases}
    {C : Component F} {x : C.points} {J : Type t} {R : J → RationalTerm.{s} C x}
    {B : Labels R X.problem.V} (M : DatumMap R B h) (hm : X.C.proper.Matches)
    (z : AdelicallyConjugateClasses (F := F) (G := C.G) x)

include hQ in
/-- It suffices to evaluate each test transfer at the ordinary Jordan
coordinate with the ratio of the two orbital measures. -/
theorem transfer
    (hout : ∀ i, M.rep i = none → ∀ b : Visible h i,
      (tests h hm i).entry b.val L.index.val = 0)
    (hin : ∀ i j (hj : M.rep i = some j) b,
      (L.scale : ℂ) * (tests h hm i).entry b.val L.index.val =
        (Nat.card (M.Fibre j) : ℂ)⁻¹ * (R j).factor z (M.labels i j hj b)) :
    M.correspondence.Transfer z (fun b => X.atLabel e (X.D.transfer b)) := by
  apply M.transfer hm z (X.atLabel e)
  · intro i hi b
    rw [DatumMap.value, L.evaluate hQ, hout i hi b, mul_zero]
  · intro i j hj b
    rw [DatumMap.value, L.evaluate hQ, hin i j hj b]

end Line
end Langlands.Stabilization.Geometric.Descent.MeasuredOrbit
