import Langlands.Endoscopy.Rigid.CanonicalExtension.Reduction
import Langlands.Endoscopy.Rigid.LevelSecondCohomology

/-!
# Existence of the extension of `Γ` by `u` with the canonical class

Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §3.2: for a
local field `F` of characteristic zero with separable closure `K` there is an extension
`1 → u → W → Γ → 1` whose class is the canonical class `ξ ∈ H²(Γ, u)`. Kaletha derives it from
Theorem 3.1 and Neukirch–Schmidt–Wingberg 2.7.7.
-/

namespace Langlands.Endoscopy.Rigid

universe u

/-- **Kaletha §3.2.** An extension of `Γ` by `u` with Kaletha's canonical class exists. -/
theorem canonicalExtensionExistence : CanonicalExtensionExistenceStatement.{u} :=
  canonicalExtensionExistence_of_levelSecond levelSecondCohomology

end Langlands.Endoscopy.Rigid
