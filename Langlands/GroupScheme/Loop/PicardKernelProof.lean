import Langlands.GroupScheme.Loop.KernelDescent
import Langlands.GroupScheme.Loop.PositiveKernel
import Langlands.GroupScheme.Loop.GrassmannianInjectiveProof
import Langlands.GroupScheme.Loop.LocalRepresentativeProof
import Langlands.GroupScheme.Loop.LoopClassDescentProof

/-! # The kernel on framed torsors under a change of integral model -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option autoImplicit false

namespace Langlands.GroupScheme.Loop

/-- The kernel on framed torsors is represented by a smooth affine quotient of jet groups,
whose dimension is the colength of the integral Lie map. -/
theorem picardKernel : PicardKernelStatement.{u} := by
  intro K _ _ G H _ _ _ _ _ _ f hf L p hp
  obtain ⟨Q, hc, ha, hs, ⟨P⟩, hdim⟩ := Jets.exists_positiveQuotient f hf
  refine ⟨Q, hc, ha, inferInstance, ?_, hdim⟩
  exact P.kernelPresentation hf L p hp
    (grassmannianInjective (k := CommRingCat.of K) G)
    (grassmannianInjective (k := CommRingCat.of K) H)
    (localRepresentative (k := CommRingCat.of K) G)
    (loopClassDescent (K := K) G)

end Langlands.GroupScheme.Loop
