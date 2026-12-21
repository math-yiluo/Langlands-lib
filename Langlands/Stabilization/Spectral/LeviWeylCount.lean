import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Torsor
import Langlands.Global.AdelicParabolicQuotient

/-! # Rational normalizer and semistandard Levi counts -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace LeviWeyl

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M)

/-- The relative Weyl group order `|W₀ᴳ|` at the maximal split torus of the presentation. -/
def ambientOrder : ℕ := Nat.card (relativeWeylGroup X.r.data.i)

/-- The relative Weyl group order `|W₀ᴹ|` computed inside the rational normalizer of the
same maximal split torus. -/
def internalOrder : ℕ :=
  let r := X.r.data
  (centralizerPoints r.i).relIndex (normalizerPoints r.i ⊓ standardLeviPoints r.i r.ν r.J)

/-- The orbit size of the Levi under the rational normalizer of the maximal split torus. -/
def orbitSize : ℕ :=
  let r := X.r.data
  (Subgroup.normalizer (standardLeviPoints r.i r.ν r.J : Set _)).relIndex (normalizerPoints r.i)

/-- The size of the quotient of the rational normalizer of the Levi by its rational points,
computed in the diagonal image in the adelic group. -/
def normalizerOrder : ℕ :=
  Nat.card (WeylGroup (rationalSubgroup F G) (parabolicLeviRationalImage F X.p X.l))

/-- Every rational conjugate containing the fixed minimal Levi occurs in the orbit
under the rational normalizer of the maximal split torus. -/
def CoversConjugates : Prop :=
  let r := X.r.data
  let L := standardLeviPoints r.i r.ν r.J
  ∀ g : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X,
    centralizerPoints r.i ≤ L.map (MulAut.conj g).toMonoidHom →
      ∃ n ∈ normalizerPoints r.i, L.map (MulAut.conj g).toMonoidHom =
        L.map (MulAut.conj n).toMonoidHom

end LeviWeyl

open LeviWeyl

/-- The rational Weyl order identity for folding Arthur's semistandard sum into
one term per rational conjugacy class. -/
def LeviWeylCountStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M),
    CoversConjugates X ∧
    ambientOrder X = orbitSize X * internalOrder X * normalizerOrder X

end Langlands.Stabilization.Spectral
