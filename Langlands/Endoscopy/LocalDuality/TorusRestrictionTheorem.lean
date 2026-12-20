import Langlands.Endoscopy.LocalDuality.CocenterClassesProof
import Langlands.Endoscopy.LocalDuality.CocenterH1Proof
import Langlands.Endoscopy.LocalDuality.CocenterInvariantProof
import Langlands.Endoscopy.LocalDuality.FiniteRecoveryProof
import Langlands.Endoscopy.LocalDuality.ReductiveDualityProof
import Langlands.Endoscopy.LocalDuality.ReductiveInvariantProof
import Langlands.Endoscopy.LocalDuality.RegularKernelProof
import Langlands.Endoscopy.LocalDuality.TorusDualityProof
import Langlands.Endoscopy.LocalDuality.TorusFundamentalProof
import Langlands.Endoscopy.LocalDuality.TorusRestrictionProof
import Langlands.Endoscopy.LocalDuality.ZExtensionClassesProof
import Langlands.Endoscopy.LocalDuality.ZExtensionLiftProof
import Langlands.Endoscopy.LocalDuality.ZExtensionRefinementProof

/-! # Restriction of local duality to tori -/

namespace Langlands.Endoscopy.LocalDuality

universe u

/-- The natural injection of locally constant first cohomology of a connected
reductive group into the torsion coinvariants of its algebraic fundamental
group, normalized on tori by the torus class map. -/
theorem reductiveInvariant_holds : ReductiveInvariant.{u} :=
  reductiveInvariant torusDuality torusFundamental cocenterClasses localCocycleComparison
    cocenterH1 cocenterInvariant regularZExtension zExtensionLift zExtensionRefinement
    zExtensionClasses

/-- For every morphism `i : T ⟶ G` from a torus to a quasi-split group over a
nonarchimedean local field, both normalized local dualities hold, restriction of
fixed dual points is continuous and injective for maximal tori, and the unique
induced map on components is dual to `i_*` on local first cohomology. -/
theorem torusRestriction : TorusRestrictionStatement.{u} :=
  torusRestrictionReduction torusDuality reductiveDuality torusFundamental
    reductiveInvariant_holds

end Langlands.Endoscopy.LocalDuality
