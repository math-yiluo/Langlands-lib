import Langlands.BaseChange.Unitary.SimilitudeGlobalTests

/-! # Global similitude trace inputs from the regular elliptic cutoff -/

set_option autoImplicit false
set_option maxRecDepth 2200

open AlgebraicGeometry CategoryTheory NumberField _root_.Algebra
open Langlands.GroupScheme Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.BaseChange.Unitary

/-- A tensor test pair with a regular elliptic cutoff supplies the trace-class
operators and finite geometric expansions on the normalized compact quotients. -/
def SimilitudeGlobalTraceInputsOfCutoff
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
  let j := AffineWeil.unit k L G
  let τ := unitGaloisAut k L G D.generator
  ∀ (d : SimilitudeTraceNormalization k G iG) (d' : SimilitudeTraceNormalization k H iH)
    (σ : SimilitudeTwistNormalization k H iH τ)
    (S : Finset (Langlands.Global.FinitePlace k))
    (U : SimilitudeTensorLevel k G S) (W : SimilitudeTensorLevel k H S)
    (f : SimilitudeTensorTest k G U) (φ : SimilitudeTensorTest k H W),
    D.v₁ ∈ S →
    SimilitudeRegularEllipticCutoff iG j τ l D.v₁ (f.atFinite D.v₁) (φ.atFinite D.v₁) →
    SimilitudeGlobalTraceInputs D d d' σ f.global φ.global

end Langlands.BaseChange.Unitary
