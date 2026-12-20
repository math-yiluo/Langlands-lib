import Langlands.Endoscopy.Weighted.RegularDescent
import Langlands.Endoscopy.Weighted.CompactLieDescentProof
import Langlands.Endoscopy.Weighted.StableLiftDescentProof

/-! # The strongly regular identity by descent and vanishing -/

namespace Langlands.Endoscopy.Weighted.Unramified

universe t u v w a b i j k x y z e l r

/-- Compare both group sums on regular generators and realize them by a single
family of comparisons on distributions. -/
theorem regularDescent :
    RegularDescentStatement.{t,u,v,w,a,b,i,j,k,x,y,z,e,l,r} := by
  intro E _ _ U _ p _ hp ι P cases
  obtain ⟨h, eval, bridge⟩ := inducedRegular.2.2 U.F ι P
  suffices sums : RegularSupportIdentity (fun d => (P d).L.rows.regular)
      (fun d j => ((P d).sums j).endoscopic) (fun d j => ((P d).sums j).transferred) from
    ⟨sums, h, bridge.mp sums, eval⟩
  intro d j
  rcases cases d j with hx | hc | ⟨C, exp, std, nstd⟩
  · obtain ⟨he, ht⟩ := (P d).excluded_zero j (h d) hx
    exact he.trans ht.symm
  · obtain ⟨he, ht⟩ := (P d).cancelled_zero j (h d) hc
    exact he.trans ht.symm
  · obtain ⟨transfer, raw⟩ := C.expansions exp
    have lie := compactLieDescent.{t,u,v,w,a,b,i,j,k} U p hp
    have rawJ (n : (P d).Y) := (raw n).trans (lie (C.node n) (std.2 n) (nstd.2 n))
    have stable := (stableLiftDescent (P d).tower ((P d).raw j)).2
      (fun n => (C.node n).X.twisted) C.row (fun n => (C.node n).innerValues)
      (fun n s => (C.proper n s).value_eq)
      (fun n => (rawJ n).trans (C.node n).innerValues.sum_eq.symm)
    calc
      ((P d).sums j).endoscopic = endoscopicRegularSum C.main.X.twisted C.main.innerValues.value :=
        C.endoscopic_eq j stable
      _ = C.main.ordinary := (lie C.main std.1 nstd.1).symm
      _ = ((P d).sums j).transferred := transfer.symm

end Langlands.Endoscopy.Weighted.Unramified
