import Langlands.Endoscopy.CoTempered.MixedSignedStatement
import Langlands.Endoscopy.CoTempered.MixedRows

/-! # The operators of the mixed comparison on `GL_N(E)` from their inputs -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

universe u t l

/-- AGIKMS Proposition 4.5.2, inductive step, and Corollary 4.5.3 on `GL_N(E)` follow from
their inputs: the representations with Arthur's action of the families built from `X`
(`ArthurRowStatement`, with the parity of `swap φ₀` from `ShapeParityStatement`), the
nonsplit extensions with the signed side of the comparison (`MixedSignedStatement`), and
the normalized holomorphic families on them (`MixedNormalizedStatement` when `X` has a
block besides the mixed block, `MixedNormalizedSingleStatement` when it has none). -/
def MixedOperatorsAssemblyStatement : Prop :=
  MixedSignedStatement.{u,t,l} → MixedNormalizedStatement.{u,t,l} →
    MixedNormalizedSingleStatement.{u,t,l} → ArthurRowStatement.{u,t,l} →
    ShapeParityStatement.{u} → MixedOperatorsGLStatement.{u,t,l}

end Langlands.Endoscopy.CoTempered
