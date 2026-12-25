import Langlands.Stabilization.Geometric.Descent.InvariantDescent

/-! # Proof of the invariant descent formula (1.4)

This module proves `InvariantDescentStatement`. The comparison over each rational
semisimple class of the quotient is `InvariantSum.fibre_sum`; its conjugation and
ellipticity hypotheses are `invariantWeight_eq_of_isConj` and
`CentralQuotient.isElliptic_iff` for the central quotient of each component. The
fibrewise identities are summed by `rationalDescentSum_of_expansion`, and the
projection `InvariantExpansion.Projects` identifies the total with the elliptic
coefficient.
-/

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

/-- Arthur's invariant formula (1.4): under the compatibility, expansion and
projection hypotheses, the weighted terms of an admissible elliptic label have
finite support and the elliptic coefficient equals their sum. -/
theorem invariantDescent : InvariantDescentStatement.{u,v,w,r} := by
  intro F _ _ G Q q S χ T A C e _ _ K Z Y hy hc hS hK hp
  have hclass : ∀ j (x y : (Q.component j).points), IsConj x y →
      invariantWeight (Q.component j).reductive S (Z.levels j) x =
      invariantWeight (Q.component j).reductive S (Z.levels j) y :=
    fun j _ _ h => invariantWeight_eq_of_isConj _ S (Z.levels j) h
  have hell : ∀ i (s : (G.component i).points), (G.component i).Semisimple s →
      (IsElliptic (G.component i).reductive s ↔
        IsElliptic (Q.component (q.index i)).reductive (rationalPoints.map (q.map i) s)) :=
    fun i s _ => (q.toCentralExtension.componentQuotient i).isElliptic_iff hc s
  obtain ⟨hfin, hsum⟩ := rationalDescentSum_of_expansion q (A.semisimple e) Z.levels Z.rep
    Y.index (fun j => (Y.row j).mass K) Z.inner (Z.fibre_sum Y hclass hell hy hc hS hK)
  exact ⟨hfin, hp.trans hsum⟩

end Langlands.Stabilization.Geometric.Descent
