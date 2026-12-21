import Langlands.Stabilization.Geometric.CentralTranslates

/-!
# The central character convention for central translates

J. Arthur, *A stable trace formula III. Proof of the main theorems* (2003), §2, p. 16. The translate
`f_z` of a test by a representative `z ∈ Z(G)_{V,o}` of a class in `Z(G)^-_{V,o}` changes by the
factor `ζ_V(c)⁻¹` when `z` is multiplied by an element of `Z(G)_{V,o}` that acts on a component of
`G_V` by `c ∈ Z_V`. The statement below says that these factors are trivial when `ζ` is trivial on
the bounded elements of `Z(F_v)` for every `v ∉ V`. Then the translates, and the forms
`I_{z,unip}(f,S)`, depend only on the class of `z`.
-/

open Langlands.Global

universe u

namespace Langlands.Stabilization.Geometric

/-- If `ζ_v` is trivial on the bounded elements of `Z(F_v)` for every `v ∉ V`, then `ζ_V(c) = 1`
for every `c ∈ Z_V` through which an element of `Z(G)_{V,o}` acting on `G_V / Z_V` trivially
acts on a component of `G_V`. -/
def CentralCharacterConventionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} (Q : GlobalCentre G)
    (Z : GlobalCentralTorus G) (ζ : Z.Character) (V : Finset (Place F)),
    ζ.TrivialOnBoundedOutside V → Q.TrivialOnTorusKernel Z V ζ

end Langlands.Stabilization.Geometric
