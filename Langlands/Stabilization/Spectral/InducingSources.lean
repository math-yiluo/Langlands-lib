import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

/-! # Inducing data for all rational Levi inclusions -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Spectral

/-- The same compact subgroup gives Iwasawa factorizations for every rational
parabolic with a specified rational Levi. -/
def HasCommonIwasawa {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (D : InductionData F G) : Prop :=
  ∀ {P M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine P.X.left]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (p : P ⟶ G) (l : M ⟶ P),
    IsParabolicSubgroup p → IsRationalLeviSubgroup l → IsIwasawaCompact p D.K

/-- One can choose common induction data at the specified smooth dimension.
With such a compact subgroup, every rational parabolic and Levi give an
inducing source with precisely the specified composite embedding. -/
def InducingSourcesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
    (IsConnectedReductive G → ∀ {d : ℕ}, SmoothOfRelativeDimension d G.X.hom →
      ∃ D : InductionData F G, D.d = d ∧ HasCommonIwasawa D) ∧
    ∀ (D : InductionData F G), HasCommonIwasawa D →
      ∀ {P M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine P.X.left]
        [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (p : P ⟶ G) (l : M ⟶ P),
        IsParabolicSubgroup p → IsRationalLeviSubgroup l →
        ∃ X : InducingParabolic D M, X.l ≫ X.p = l ≫ p

end Langlands.Stabilization.Spectral
