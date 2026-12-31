import Langlands.Endoscopy.Rigid.Global.TateLatticeH2Proof
import Langlands.Endoscopy.Rigid.Global.ThetaSurjectivityReductionProof

/-! # Surjectivity of evaluation of the global rigid class -/

namespace Langlands.Endoscopy.Rigid.Global

universe u v

/-- Distinguished finite projections suffice for surjectivity in finite coefficients. -/
theorem thetaSurjectivity : ThetaSurjectivityStatement.{u,v} :=
  thetaSurjectivityReduction.{u,v} tateLatticeH2.{u}

end Langlands.Endoscopy.Rigid.Global
