import Langlands.Stabilization.Local.AdelicInduction

/-! # From actual finite-place weighted rows to proper spectral cancellation -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Langlands.Stabilization.Local.AdelicInduction

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Spectral Descent
open Weighted PadicInduction
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  WeightedCharacters.SphericalModel.affine WeightedCharacters.SphericalModel.finiteType

universe v w v' w' u

private theorem readInterval (laws : SourceStabilityLaws.{0})
    {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k] {X : SourceSpace k}
    {P : ComparisonDomain} {W : Type} [Group W] [TopologicalSpace W]
    {H : WeightedCharacters.LocalComparison.{0,0,0,0,0,0} W} {O : H.Geometry}
    (proper : Proper (ComparisonAssertion P) X) (rows : ReadsRows X P O) :
    ∀ l g, l ≤ g → g ≠ ⊤ → ∀ j ∈ O.regular l g, O.endoscopic l g j = O.ordinary l g j := by
  intro l g hlt hg j hj
  obtain ⟨N, Y, A, hA, s, B, C, hC, e, r, read⟩ := rows l g hlt hg
  obtain ⟨ord, endo⟩ := read ⟨j, hj⟩
  have h := proper A hA s B C hC
  have hr := (laws Y N).1 B
  have equal := (((laws Y N).2.2 _ _).1 _).mp h _ (hr.1 (hr.2 (r ⟨j, hj⟩)))
  exact endo.trans ((congrArg (fun f => LinearMap.comp f e.toLinearMap) equal).trans ord.symm)

theorem adelicInduction : Statement.{v,w,v',w',u} := by
  intro loc laws comparison descent F _ _ G M _ _ _ _ D E R K ram V I S B _ _ P A T hyp
  have spec : T.SpectralInduction := ⟨rfl, fun m => ⟨rfl, hyp.2 m⟩⟩
  refine ⟨?_, spec, ?_⟩
  · intro p
    have r := (loc.2 laws P (A p).t (A p).L).2
    exact ⟨r.1 (hyp.1 p).1, r.2.1 (hyp.1 p).2⟩
  intro H rows infRows
  have geo : H.GeometricInduction := by
    rintro (p | p) i
    · exact infRows p i
    by_cases h : p ∈ V
    · exact readInterval laws (hyp.1 ⟨p, h⟩).1 (rows.2 ⟨p, h⟩ i)
    · exact (rows.1 p h).false i |>.elim
  refine ⟨geo, ?_⟩
  intro transfer
  exact (comparison descent T (transfer geo) (Or.inr spec)).2

end Langlands.Stabilization.Local.AdelicInduction
