import Langlands.Global.Adelic
import Langlands.Global.AdelicFunctoriality.Norm
import Mathlib.FieldTheory.Galois.GaloisClosure

open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Local.RealizeExtension

universe u v

/-- A finite Galois enlargement containing the prescribed global splitting
field and realizing a given finite local extension at every place above `p`. -/
def Statement : Prop :=
  ∀ {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (p : FinitePlace F) (E : FiniteGaloisIntermediateField F Ω)
    (S : Type v) [Field S] [Algebra (FiniteCompletion F p) S]
    [FiniteDimensional (FiniteCompletion F p) S],
    ∃ E' : FiniteGaloisIntermediateField F Ω, E ≤ E' ∧
      letI := NumberField.of_module_finite F E'
      ∀ w : FinitePlacesAbove E' p,
        Nonempty (S →ₐ[FiniteCompletion F p] FiniteCompletion E' w.val)

end Langlands.Stabilization.Local.RealizeExtension
