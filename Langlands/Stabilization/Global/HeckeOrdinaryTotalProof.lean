import Langlands.Stabilization.Global.HeckeOrdinaryTotal

namespace Langlands.Stabilization.Global

universe r u v w a y

/-- The connected discrete comparison in both summation orders, with stable
values on all compatible lifts. -/
theorem heckeOrdinaryTotal : HeckeOrdinaryTotalStatement.{r,u,v,w,a,y} := by
  intro F _ _ Idx A D N R hc P h hh i hp f
  exact HeckeOrdinaryTotal.comparison hc i f hh hp

end Langlands.Stabilization.Global
