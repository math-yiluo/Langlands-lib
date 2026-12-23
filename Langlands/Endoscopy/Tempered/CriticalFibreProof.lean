import Langlands.Endoscopy.Tempered.CriticalFibreStatement

/-! # Regrouping the two finite-level remainders -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.StandardModel Langlands.Stabilization.Global
open HeckeSpectrum FibreComparison TwistedBalance

universe u i w v k r

set_option maxHeartbeats 1500000 in
theorem criticalFibre : CriticalFibreStatement.{u,i,w,v,k,r} := by
  intro fibre cor levels descent term sum compare split fixed joint ordinary discrete
    partition mult fibres sigma F _ _ K _ _ _ A N Z E W _ _ L a B P C' J φ res g G t c q
    Idx O I R S stab classes V _ _ _ _ _ _ κ H _ _ norm norms chars full
  have ht : 0 ≤ t := (cor levels descent term sum compare P).1 φ
  obtain ⟨C, R', C'', expanded, specialize⟩ :=
    fibre cor levels descent term sum compare split fixed joint ordinary discrete partition mult
      P G.X O I R S stab H norm G.D norms chars full (res.spectrum g)
  have eq : C t = G.invariant t :=
    (descent levels G.X.U G.X.D G.X.levels G.X.V (I t) (R t) (stab.trace t ht)).2.2.1.unique
      (expanded.trace t ht) classes
  obtain ⟨spec, atParam⟩ := specialize G.T
  obtain ⟨main, ⟨trace, _, _, _, atLevel, _⟩, _⟩ := atParam φ
  refine ⟨C, R', C'', expanded, spec, eq, ?_⟩
  intro M hs ha h R₀ _ ψ p X b T regroup
  suffices grouped : Grouped X hs ha h (distributions J φ M g) b T from
    ⟨grouped, fibres.2 sigma hs ha h X (distributions J φ M g) b T grouped⟩
  have inv (f : J.system.Test g.val) (U) (fU : G.X.Level U)
      (hf : includeLevel fU = ⟨f.val, f.property.1⟩) :
      (distributions J φ M g).invariant f = P.form q C φ (includeLevel fU) := by
    change G.X.component q (G.invariant t) c _ = G.X.component q (C t) c _
    rw [eq]
    exact congrArg (G.X.component q (G.invariant t) c) hf.symm
  constructor
  · intro f
    obtain ⟨U, hU, fU, Y, hf, _, radius, spectral, _⟩ := regroup f
    have tr : (distributions J φ M g).zeroR f = main (includeLevel fU) := by
      rw [hf]
      exact (trace _).2.symm
    exact (congrArg₂ (· - ·) (inv f U fU hf) tr).trans
      (((atLevel U hU radius).2 fU).1.trans spectral)
  · intro f
    obtain ⟨U, hU, fU, Y, hf, matchY, _, _, endo⟩ := regroup f
    have value := (inv f U fU hf).trans (spec.level φ U hU fU Y matchY)
    exact (congrArg (· - (stable J φ g.val f - M g f)) value).trans
      ((sub_sub_eq_add_sub _ _ _).trans ((add_sub_right_comm _ _ _).trans endo))

end Langlands.Endoscopy.Tempered
