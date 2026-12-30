import Langlands.Endoscopy.Rigid.Global.TateLatticeH2Statement
import Langlands.Endoscopy.Rigid.Global.ThetaSurjectivityStatement

/-! # Reduction of global evaluation to the relative lattice comparison -/

namespace Langlands.Endoscopy.Rigid.Global

universe u v

/-- The relative degree-two comparison for integral lattices suffices for
surjectivity of global evaluation in all finite coefficients. -/
def ThetaSurjectivityReduction : Prop :=
  TateLatticeH2Statement.{u} → ThetaSurjectivityStatement.{u,v}

end Langlands.Endoscopy.Rigid.Global
