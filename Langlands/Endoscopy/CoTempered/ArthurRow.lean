import Langlands.Endoscopy.CoTempered.ArthurRowReduction
import Langlands.Endoscopy.CoTempered.ArthurNormalization
import Langlands.Endoscopy.CoTempered.ConjugateSelfDualTwist

/-! # Representations of `GL_N(E)` with Arthur's action (AGIKMS §1.4) -/

namespace Langlands.Endoscopy.CoTempered

universe u t l

/-- For a family of conjugate-self-dual A-parameters, a representation of `GL_N(E)` with the
L-parameter `⊕ associatedArtinRep (Y j)` exists, with Arthur's normalized twisted action. -/
theorem arthurRow : ArthurRowStatement.{u,t,l} :=
  arthurRowReduction conjugateSelfDualTwist twistStableNormalization

end Langlands.Endoscopy.CoTempered
