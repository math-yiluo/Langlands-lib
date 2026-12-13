import Langlands.Representation.RealReductive.Bridge.ClozelComplexTestStatement

namespace Langlands.RealReductive.Bridge
open Langlands.Shimura.ClozelRealPlace

def ClozelCompactPairReductionStatement : Prop :=
  ∀ n : ℕ, ClozelComplexTestStatement n → CompactPlacePair n

end Langlands.RealReductive.Bridge
