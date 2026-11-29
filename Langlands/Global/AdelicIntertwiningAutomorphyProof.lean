import Langlands.Global.AdelicIntertwiningAutomorphyReduction
import Langlands.Global.AdelicIntertwiningSmoothSlicesProof
import Langlands.Global.AdelicIntertwiningUniformCenterIdealProof

/-! # Uniform automorphy of regular adelic intertwining integrals -/

universe u

namespace Langlands.Global

/-- At every sufficiently regular parameter the intertwining operator is automorphic on the
target parabolic quotient. One finite-codimensional ideal of the archimedean enveloping center
annihilates every infinite slice for all these parameters. -/
theorem intertwiningUniformAutomorphy : IntertwiningUniformAutomorphyStatement.{u} :=
  intertwiningUniformAutomorphyReduction intertwiningSmoothSlices intertwiningUniformCenterIdeal

end Langlands.Global
