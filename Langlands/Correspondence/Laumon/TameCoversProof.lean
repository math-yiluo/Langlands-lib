import Langlands.Correspondence.Laumon.TameCoverSurjectivity
import Langlands.Correspondence.Laumon.TameInertiaProof
import Langlands.Correspondence.Laumon.GeometricTameKummerCofinalityProof

/-! # The arithmetic and geometric tame comparisons for the punctured line -/

namespace Langlands.Henniart.Laumon

universe u

/-- **The tame comparison for the punctured line** (Laumon 1987, Lemme (2.2.2.1)). For a finite
field `k` and an end `e`, the local monodromy `ρ = gmLocalMonodromy k e` identifies the tame
quotient of the Galois group of the end field with the quotient of `π₁(𝔾_m)` acting on the covers
tame at `0` and at `∞`: the inverse image under `ρ` of the kernel of that action is the wild
inertia, every element of `π₁(𝔾_m)` is `ρ(σ)` modulo the kernel, inertia maps into the geometric
fundamental group, and every geometric element is `ρ(σ)` modulo the kernel for an inertia element
`σ`. -/
theorem tamePuncturedLineEquivalence : TamePuncturedLineEquivalenceStatement.{u} :=
  tamePuncturedLineEquivalence_of_cofinality_of_localTameInertia geometricTameKummerCofinality
    localTameInertiaQuotient

end Langlands.Henniart.Laumon
