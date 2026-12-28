import Langlands.Stabilization.Elliptic.TorusLocalizationFiniteMain
import Langlands.Stabilization.Elliptic.AdelicTorusDualityProof
import Langlands.ClassFieldTheory.Global.RealFundamentalClassProof

/-! # The torus localization formula of Langlands–Shelstad (6.3.1) -/

namespace Langlands.Endoscopy.TransferFactor.Global

open Langlands.Stabilization.Elliptic Langlands.ClassFieldTheory.Global
open TorusTransfer

/-- The specified local cup values have finite multiplicative support and their product
is the adelic torus value, for every family of embeddings. -/
theorem torusLocalization : TorusLocalizationStatement :=
  torusLocalization_of_places globalTorusTateNakayama
    (fun _ _ _ T hT i κ v => finite_realization T v hT i κ)
    (fun _ _ _ T => real_realization T realFundamentalClassStatement)

end Langlands.Endoscopy.TransferFactor.Global
