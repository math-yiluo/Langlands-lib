import Langlands.AbelianScheme.ComplexAppellHumbertPositiveMultipleReduction
import Langlands.AlgebraicGeometry.PointManifold.CompactImmersionZariskiClosed

/-! # A positive Appell–Humbert form has a multiple carried by an ample line bundle -/

namespace Langlands.AbelianScheme

/-- **Lefschetz and Chow for positive Appell–Humbert forms** (Mumford, *Abelian Varieties*,
Chapter I, §3). For a positive Appell–Humbert form on the complex points of an abelian scheme
over `ℂ`, a positive multiple of the form is the Appell–Humbert form of an ample line bundle. -/
theorem complexAppellHumbertPositiveMultiple : ComplexAppellHumbertPositiveMultipleStatement :=
  complexAppellHumbertPositiveMultiple_of_compactImmersion
    Langlands.AlgebraicGeometry.PointManifold.compactImmersionZariskiClosed

end Langlands.AbelianScheme
