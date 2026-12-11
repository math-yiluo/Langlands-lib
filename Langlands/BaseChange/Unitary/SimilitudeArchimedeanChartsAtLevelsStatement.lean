import Langlands.BaseChange.Unitary.SimilitudeGlobalTests

/-! # Real similitude charts at finite levels -/

set_option autoImplicit false
set_option maxRecDepth 2200

open NumberField _root_.Algebra

namespace Langlands.BaseChange.Unitary

/-- Every pair of finite levels admits compatible real charts, with the
scalar torus kernels acting trivially at the respective levels. -/
def SimilitudeArchimedeanChartsAtLevels
    {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
    [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
    [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
    [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
    {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l) : Prop :=
  let G := globalSimilitudeGroup D.basis D.involution.involution
  let H := restrictedSimilitudeGroup D.basis D.involution.involution L
  ∀ (S : Finset (Langlands.Global.FinitePlace k))
    (U : SimilitudeTensorLevel k G S) (W : SimilitudeTensorLevel k H S),
    ∃ a : SimilitudeGlobalArchimedeanCharts D, a.base.AtLevel U ∧ a.extension.AtLevel W

end Langlands.BaseChange.Unitary
