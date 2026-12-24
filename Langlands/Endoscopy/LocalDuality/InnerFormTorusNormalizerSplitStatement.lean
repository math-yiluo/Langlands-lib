import Langlands.Endoscopy.LocalDuality.InnerFormTorusNormalizerStatement
import Langlands.Endoscopy.LocalDuality.InnerFormStableTorusStatement
import Langlands.Endoscopy.LocalDuality.TorusPointsStructureStatement

/-! # The torus normalizer of an inner form from a stable maximal torus -/

namespace Langlands.Endoscopy.LocalDuality

universe u

/-- The subgroups of `InnerFormTorusNormalizerStatement` come from a `⋆`-stable maximal torus
(`InnerFormStableTorusStatement`) and the structure of maximal tori on `K`-points
(`TorusPointsStructureStatement`): `N` is the normalizer of `T` in `G(K)`, `C` its centralizer in
`G0`, and Springer's lemma (Serre, *Galois cohomology*, III.4.3, Lemma 6, by way of III.2.2,
Lemma 1) follows from the existence of a stable maximal torus for the twist by `b c` and
conjugacy of maximal tori. -/
def InnerFormTorusNormalizerSplitStatement : Prop :=
  InnerFormStableTorusStatement.{u} → TorusPointsStructureStatement.{u} →
    InnerFormTorusNormalizerStatement.{u}

end Langlands.Endoscopy.LocalDuality
