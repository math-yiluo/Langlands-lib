import Langlands.Stabilization.Conventions.LeviHeight
import Langlands.TraceFormula.TwistedDiscrete.NormalizedSlice
import Langlands.Global.AdelicIwasawaHeight

/-! # Recovering the spectral height from the Levi pairing -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Conventions

open Global Global.AdelicGroupPoints Global.RestrictionSplitCentre GroupScheme
open TraceFormula.TwistedDiscrete.NormalizedDiscrete

universe u

/-- The spectral projection is characterized by invariant characters, including
at an Iwasawa decomposition of the translated point. The final clause identifies
the central image of the spectral height space. -/
def ProjectedHeightStatement : Prop :=
  ∀ (k : Type) [Field k] [NumberField k]
    (M : GroupScheme (Spec (CommRingCat.of k))) [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] (hM : IsConnectedReductive M)
    (A : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    (B : Datum hM A) (δ : M ≅ M),
    (∀ x, B.θ x = AdelicGroupPoints.map k M M δ.hom x) →
    (∀ (Y : A) (L : RealCharacterDual k M), Y = B.project L ↔
      ∀ χ : invariantCharacter δ, B.embed Y χ.val = L χ.val) ∧
    (∀ (Y : A) (m : AdelicGroupPoints k M), Y = B.height m ↔
      ∀ χ : invariantCharacter δ, B.embed Y χ.val = mwLeviLog δ (m * B.a) χ) ∧
    (∀ (G P U : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left]
      [IsAffine P.X.left] (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left]
      (K : Subgroup (AdelicGroupPoints k G)) (hK : IsIwasawaCompact p K)
      (_hU : IsUnipotent U) (iU : U ⟶ P) (l : M ⟶ P) (q : P ⟶ M), l ≫ q = 𝟙 M →
      ∀ (u₀ : AdelicGroupPoints k U) (m : AdelicGroupPoints k M)
        (r : AdelicGroupPoints k G), r ∈ K →
      B.project (realCharacterDualMap k P M q (hK.height (AdelicGroupPoints.map k P G p
        (AdelicGroupPoints.map k U P iU u₀ * AdelicGroupPoints.map k M P l (m * B.a)) * r))) =
        B.height m) ∧
    (δ = Iso.refl M → ∀ m : AdelicGroupPoints k M,
      B.embed (B.height m) = characterLog k M (m * B.a) ∧
      (B.a = 1 → B.embed (B.height m) = characterLog k M m)) ∧
    ((∀ g ∈ canonicalSubgroup k M, B.θ g ∈ canonicalSubgroup k M) →
      Set.range B.lift = {g | g ∈ canonicalSubgroup k M ∧ B.θ g = g})

end Langlands.Stabilization.Conventions
