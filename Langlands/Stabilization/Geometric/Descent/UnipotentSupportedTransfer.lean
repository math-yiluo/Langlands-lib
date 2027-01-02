import Langlands.Stabilization.Geometric.Descent.MeasuredLineEntry

/-! # Transfer comparisons on the support of the stable coefficients -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

universe s t

namespace Langlands.Stabilization.Geometric.Descent

open Parameter UnipotentSource

variable {F : Type} [Field F] [NumberField F] {P : CoefficientSystem.{0,0,0,0} F}
    {W : P.Resolved} {C : Component F} {x : C.points}
    {J : Type t} {R : J → RationalTerm.{s} C x}

namespace UnipotentSource.DatumMap

variable {A : CoefficientCase.{0,0,0,0} F} {h : A ∈ W.cases} {B : Labels R A.V}
    (M : DatumMap R B h) (hm : A.C.proper.Matches)
    (z : AdelicallyConjugateClasses (F := F) (G := C.G) x) (V : (A.D.Γ → ℂ) → ℂ)

/-- The two forms of the support restriction agree for a matched datum. -/
theorem stable_coeff (i : Option A.C.proper.reps.Index) (j : J) (hj : M.rep i = some j)
    (b : Visible h i) :
    (stable h i b).coeff = (R j).coeff (M.labels i j hj b) :=
  (StableLeviLabel.Related.coeff_eq W coefficientRecursion (M.paired i j hj b)).trans
    (B.value j _).symm

/-- Off the image of the matching one only needs vanishing on supported
sources. On the image one can test support at the common parameter. -/
structure Supported : Prop where
  outside : ∀ i, M.rep i = none → ∀ b : Visible h i, (stable h i b).coeff ≠ 0 →
    value hm V i b = 0
  inside : ∀ i j (hj : M.rep i = some j) b, (R j).coeff (M.labels i j hj b) ≠ 0 →
    value hm V i b = (Nat.card (M.Fibre j) : ℂ)⁻¹ * (R j).factor z (M.labels i j hj b)

variable {M hm z V}

/-- Restrict to the finite rows of the actual unipotent expansion. -/
def Supported.assignment (H : M.Supported hm z V) (hc : A.C.EllipticComparison) :
    RationalTerm.Assignment R z A.C.unipotentCoeff
      (fun a => V (A.D.transfer (A.C.unipotentLabel a))) := by
  have hs (a : A.C.UnipotentRow) : (label h (index h hc a)).coeff ≠ 0 := by
    exact (Set.ext_iff.mp (range_index h hc) _).mp ⟨a,rfl⟩
  have he (a : A.C.UnipotentRow) :
      V (A.D.transfer (A.C.unipotentLabel a)) =
        value hm V (read h M.toral (index h hc a)).1 (read h M.toral (index h hc a)).2 := by
    rw [← image_index h hc a]
    exact congrArg V (funext (entry h M.toral hm _)).symm
  refine ⟨fun a => M.target (index h hc a), fun a => M.correspondence.scale (index h hc a),
    ?_, M.correspondence.normalized hc, ?_⟩
  · intro a ha
    rw [he a, H.outside _ ((M.slot_none_iff _ _).mp ha) _ (by
      rw [read_label]; exact hs a), mul_zero]
  · intro a j u ha _
    have hu := hs a
    rw [M.correspondence.coeff_eq _ j u ha] at hu
    obtain ⟨hj,rfl⟩ := (M.slot_some_iff _ _ _ _).mp ha
    rw [he a, M.correspondence.scale_eq _ _ _ ha, Nat.card_congr (M.fibreEquiv _ _)]
    exact H.inside _ _ hj _ hu

end UnipotentSource.DatumMap

namespace MeasuredOrbit.Line

variable {G Q : GlobalKGroup F} {S : Finset (Place F)} {q : GlobalCentralExtension G Q}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {e : A.Γ} {K : ∀ i, Levels (G.component i).G} {a : χ.OrbitalClass S}
    {d : RationalFibre q (A.semisimple (A.orbital a))} {p : RationalFibre.BoundedRep K d}
    {X : MeasuredOrbit.{0,0,0,0} p} (L : X.Line e)
    (hQ : Q.toMultipleGroup.SimplyConnectedDerived)
    {h : X.problem ∈ W.cases} {B : Labels R X.problem.V}
    (M : DatumMap R B h) (hm : X.C.proper.Matches)
    (z : AdelicallyConjugateClasses (F := F) (G := C.G) x)

include hQ in
theorem supported
    (hout : ∀ i, M.rep i = none → ∀ b : Visible h i, (stable h i b).coeff ≠ 0 →
      (tests h hm i).entry b.val L.index.val = 0)
    (hin : ∀ i j (hj : M.rep i = some j) b, (R j).coeff (M.labels i j hj b) ≠ 0 →
      (L.scale : ℂ) * (tests h hm i).entry b.val L.index.val =
        (Nat.card (M.Fibre j) : ℂ)⁻¹ * (R j).factor z (M.labels i j hj b)) :
    M.Supported hm z (X.atLabel e) := by
  constructor
  · intro i hi b hb
    rw [DatumMap.value, L.evaluate hQ, hout i hi b hb, mul_zero]
  · intro i j hj b hb
    rw [DatumMap.value, L.evaluate hQ, hin i j hj b hb]

end MeasuredOrbit.Line
end Langlands.Stabilization.Geometric.Descent
