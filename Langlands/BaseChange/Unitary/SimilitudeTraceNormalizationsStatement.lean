import Langlands.BaseChange.Unitary.SimilitudeGlobalTests

/-! # Existence of the trace normalizations for the definite similitude groups -/

set_option autoImplicit false

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.BaseChange.Unitary

/-- The two compact quotients admit trace normalizations compatible with the
coefficient twist and the diagonal positive scalar Haar measure. -/
def SimilitudeTraceNormalizations
    {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
    [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
    [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
    [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
    {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l) : Prop :=
  let G := globalSimilitudeGroup D.basis D.involution.involution
  let H := restrictedSimilitudeGroup D.basis D.involution.involution L
  let iG := Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus
    D.basis D.involution.involution
  let iH := restrictedScalarTorus D.basis D.involution.involution L
  let τ := unitGaloisAut k L G D.generator
  ∃ (d : SimilitudeTraceNormalization k G iG) (d' : SimilitudeTraceNormalization k H iH)
    (_ : SimilitudeTwistNormalization k H iH τ), SimilitudeDiagonalHaarComparison D d d'

end Langlands.BaseChange.Unitary
