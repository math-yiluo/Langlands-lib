import Langlands.GaloisCohomology.Global.BrauerSequence.Statement

/-! # Reciprocity for the sign of a two-torsion Brauer class -/

noncomputable section

namespace Langlands.Stabilization.Singular

open ProfiniteCohomology Galois GaloisCohomology NumberField IsDedekindDomain
open scoped Classical

set_option autoImplicit false

/-- Read a local Brauer class killed by two as a sign. -/
def brauerSign {B : Type*} [Zero B] (b : B) : ℤˣ := if b = 0 then 1 else -1

/-- The arithmetic product calculation of Kottwitz (1983), p. 297, over a number field. -/
def BrauerSignStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Ω : Type) [Field Ω] [Algebra F Ω]
    [IsSepClosure F Ω] (ι : PlaceEmbeddings F Ω) (b : cohomology (unitsModule F Ω) 2),
    b + b = 0 →
    let e := fun v => brauerSign (brauerLocalization ι v 2 b)
    let arch := fun w => brauerSign (realBrauerLocalization ι w 2 b)
    (Function.mulSupport e).Finite ∧ (∏ᶠ v, e v) * ∏ w, arch w = 1

end Langlands.Stabilization.Singular
