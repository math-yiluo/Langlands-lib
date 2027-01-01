import Langlands.Endoscopy.Cover.Levi.ReductionNorms

/-! # Preservation and reflection of quadratic norms under a signed reduction -/

namespace Langlands.Endoscopy.Cover
open _root_.AlgebraicGeometry GroupScheme

universe u v w

/-- Kaletha, Corollary 5.3.3(4), expressed by the kernels of the two quadratic
characters. No Weil group or choice of Artin data occurs among the inputs. -/
def QuadraticReductionStatement : Prop :=
  ∀ {F K : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} {A : Type w}
    [Finite R] [Finite A] (D : CoverDatum F K S R) (E : CoverDatum F K T A)
    (π : AdmissibleSet.Reduction D.toAdmissibleSet E.toAdmissibleSet),
    ∀ a, D.Symmetric a → ∀ x ∈ D.pairUnits a, E.IsNorm (π a) (π.norm a x) ↔ D.IsNorm a x

end Langlands.Endoscopy.Cover
