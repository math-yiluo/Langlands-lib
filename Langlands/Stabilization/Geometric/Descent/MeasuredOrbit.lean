import Langlands.Stabilization.Geometric.Descent.MeasuredBlock
import Langlands.Stabilization.Geometric.Descent.LineOrbitSum
import Langlands.Stabilization.Geometric.Descent.RationalBlock

/-! # Computing a projected rational coefficient before either change of basis -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {f : RawInvariant χ S}

namespace RawInvariant

theorem rescale_fibreValue {e : A.Γ} (w : A.Γ → ℂˣ)
    (hp : e ∈ A.Γell → f.Projection (q := q) C e K)
    (hp' : e ∈ (A.rescale w).Γell → f.Projection (q := q) (C.rescale w) e K)
    (d : RationalFibre q (A.semisimple e)) :
    fibreValue hp' d = ((w e)⁻¹ : ℂˣ).val * fibreValue hp d := by
  by_cases he : e ∈ A.Γell
  · obtain ⟨Y, hy⟩ := (hp he).finite
    rw [fibreValue_eq hp' he (Y.rescale w) hy, fibreValue_eq hp he Y hy]
    unfold InvariantExpansion.fibreMass
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (Y.row i).rescale_mass w (Y.label i)
  · rw [fibreValue_zero hp' he, fibreValue_zero hp he, Pi.zero_apply, mul_zero]

end RawInvariant

variable {a : χ.OrbitalClass S} {d : RationalFibre q (A.semisimple (A.orbital a))}
    {p : RationalFibre.BoundedRep K d}

/-- Local coefficient data before choosing the two systems of coordinates. -/
structure MeasuredOrbit (p : RationalFibre.BoundedRep K d) where
  H : GlobalKGroup F
  l : H.Index
  E : GlobalDescendant q p.s H l
  U : GeometricTests (E.character χ) S
  D : DistributionBasis (E.character χ) S U
  C : CoefficientFamilies.{u,v,w,r} D
  R : (p.descendantSlice T.arch E).GermTransport A D .ordinary
  measured : MeasuredBlock R (A.orbital a).1 (A.semisimple (A.orbital a))

namespace MeasuredOrbit

variable (X : MeasuredOrbit.{u,v,w,r} p)

def value : ℂ := X.R.lineOrbitSum (q.index p.i) (rationalPoints.map (q.map p.i) p.s)
  (A.invariant (A.orbital a)) X.C.aEll

def endoscopicValue : ℂ := X.R.lineOrbitSum (q.index p.i) (rationalPoints.map (q.map p.i) p.s)
  (A.invariant (A.orbital a)) X.C.aEndEll

variable {s : X.D.Γ → ℂˣ} {w : A.Γ → ℂˣ}
    (hs : X.D.FixesRegular s) (hw : A.FixesRegular w)
    (I : ((X.R.rescaleDescendant hs).rescale hw).BlockInput
      (A.orbital a).1 (A.semisimple (A.orbital a)))

def block : RationalBlock.{u,v,w,r} (A := A.rescale w) (a := a) p where
  H := X.H
  l := X.l
  E := X.E
  U := X.U
  D := X.D.rescale s
  C := X.C.rescale s
  R := (X.R.rescaleDescendant hs).rescale hw
  input := I

theorem values {b : (X.block hs hw I).Unip} (hb : (X.block hs hw I).Matches b) :
    X.value = (w (A.orbital a) : ℂ) * (X.block hs hw I).value b ∧
    X.endoscopicValue = (w (A.orbital a) : ℂ) *
      (X.E.localDescendant S).normalizedRationalOrbit (q.index p.i)
        (rationalPoints.map (q.map p.i) p.s) I.compatible (X.C.rescale s).aEndEll b := by
  let Y := X.block hs hw I
  have h : (A.rescale w).invariant (A.orbital a) = Y.R.ordinary b :=
    AgreesOn.unique_ambient hb (fun _ _ ht => Y.R.transport_eval _ ht) Y.R.exists_test
  have he : (X.R.rescaleDescendant hs).ordinary b =
      (w (A.orbital a) : ℂ) • A.invariant (A.orbital a) :=
    ((X.R.rescaleDescendant hs).rescale_transport hw _).symm.trans
      (h.symm.trans (A.rescale_invariant w _))
  exact JordanSlice.GermTransport.lineOrbitSum_coefficients hs I.compatible he (q.index p.i)
    (rationalPoints.map (q.map p.i) p.s) X.C

theorem fibreValue (hp : A.orbital a ∈ A.Γell → f.Projection (q := q) C (A.orbital a) K)
    (hi : C.EllipticInputs) (W : (X.block hs hw I).Rows f)
    (hK : HyperspecialOutside S (K p.i))
    (hint : ∀ᶠ v in cofinite, G.integralLevels p.i v ≤ K p.i v) :
    RawInvariant.fibreValue hp d = X.value := by
  have hp' : A.orbital a ∈ (A.rescale w).Γell →
      f.Projection (q := q) (C.rescale w) (A.orbital a) K :=
    fun he => (RawInvariant.rescale_projection w).mpr (hp he)
  obtain ⟨b, hb⟩ := (X.block hs hw I).exists_matches
  have h := RawInvariant.fibreValue_of_block hp' ((C.rescale_inputs w).mpr hi)
    (X.block hs hw I) W hK hint hb
  rw [(X.values hs hw I hb).1, ← h, RawInvariant.rescale_fibreValue w hp hp',
    ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

end MeasuredOrbit
end Langlands.Stabilization.Geometric.Descent
