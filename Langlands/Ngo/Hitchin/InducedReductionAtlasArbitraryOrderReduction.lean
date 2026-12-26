import Langlands.Ngo.Hitchin.InducedReductionAtlasArbitraryOrder
import Langlands.Ngo.Hitchin.UnitPowerBunAtlas
import Langlands.Ngo.Hitchin.ExtensionPresentation
import Langlands.Ngo.Hitchin.InducedNeutralLifts

/-! # Lifted charts for the norm and differences from bundle charts and geometric lifting -/

universe u v w e

namespace Langlands.Ngo.Hitchin

/-- Smooth charts for bundles under powers of the restriction of units, extension of smooth
presentations along smooth surjections with geometric lifting, and geometric lifting along
the two neutral norm presentations together give the lifted Picard charts for the norm and
the differences on an induced torus over a curve, for groups of arbitrary order. -/
def InducedReductionAtlasArbitraryOrderReductionStatement : Prop :=
  UnitPowerBunAtlasStatement.{u, w} → UnitPowerBunAtlasStatement.{u, max w v} →
    ExtensionPresentationStatement.{u} → InducedNeutralLiftsStatement.{u, v, w, e} →
      InducedReductionAtlasArbitraryOrderStatement.{u, v, w, e}

end Langlands.Ngo.Hitchin
