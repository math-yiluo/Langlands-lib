import Langlands.Endoscopy.GlobalPacket.Exhaustion.SimpleInputs

/-! # From spectral stabilization to the ordinary assembly inputs -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 5500000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe r u v w z i p b m y

theorem simpleInputs : SimpleInputsStatement.{r,u,v,w,z,i,p,b,m,y} := by
  intro hp hsys hc hr hl F _ _ Idx A D X _ _ K ram I T S B P E _ _ _ C n N d O Φ Y Z R Q h
    J hb frames locals j G₀ G s a hpl
  let _ := Z.affine j.val
  let _ := Z.finiteType j.val
  have hx := Y.conclusion hc Q h hr hl frames locals hb j
  refine ⟨hx.2.2.1, fun ψ => ?_, hp G.X hpl (h.spherical s) _ _ (h.trace s 0 le_rfl), fun U => ?_⟩
  · exact congrArg (fun S : Set G.D.Parts => (SelectedTrace.space S).comap G.discrete.subtype)
      (a.parts_eq G.T.transfer.val (G.P.t ψ) (G.P.c ψ))
  have hs := hsys U (D.proper s) (h.admissible s)
  let Y' (t : ℝ) : (U.system (D.proper s)).Classes :=
    if ht : 0 ≤ t then U.rows (D.proper s) (G.stable t) (Q.proper h Y.expansions t ht j).C'
    else fun _ => 0
  have hy (t : ℝ) (ht : 0 ≤ t) : Y' t = U.rows (D.proper s) (G.stable t)
      (Q.proper h Y.expansions t ht j).C' := dite_eq_left ht
  refine ⟨Y', ⟨?_⟩, hy⟩
  refine @AssemblyInputs.mk F _ _ E _ _ _ C n G a.M.A _ _ _ _ _ a.M.κ a.H a.M.levis a.M.classes
    (D.C s).invariant (D.R s) _ (U.system (D.proper s)) Y' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Y.inputs.rigid.injective
  · exact fun t ht c hn => (a.parts_eq G.T.transfer.val t c).trans (hx.2.1 t ht c hn)
  · exact {
      common := fun _ _ _ _ => rfl
      m := (frames j).m
      Z := (frames j).Z
      J := (frames j).J
      adapted := (frames j).adapted
      casimir := (frames j).casimir
      mass := (frames j).mass }
  · exact a.discrete.characters_of_spherical a.spherical
  · exact a.full
  · exact a.height
  · exact a.ordinary
  · exact hs.1
  · exact fun t ht => (Q.proper h Y.expansions t ht j).trace
  · exact fun t ht => (Q.proper h Y.expansions t ht j).classes
  · intro t ht
    rw [hy t ht]
    exact (hs.2.2 G.T.transfer.val (G.invariant t) (G.stable t) (Q.proper h Y.expansions t ht j).C'
      (Y.expansions.stable t ht j.val).stable).1.mpr
        ((Z.proper_comparison Φ R h Y.expansions j t ht (Q.products j t ht)).2 G.T.transfer.val)
  · exact fun V hv t ht => a.radius (D.C s) hr hl (Q.reads j) V hv t ht


end Langlands.Endoscopy.GlobalPacket.Exhaustion
