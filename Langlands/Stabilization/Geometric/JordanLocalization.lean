import Langlands.Stabilization.Geometric.OrbitalClasses

/-! # Semisimple parts under localization of a component -/

universe u

namespace Langlands.Stabilization.Geometric

/-- When a point and its localization have Jordan decompositions, the
specified semisimple parts correspond under the localization homomorphism. -/
def JordanLocalizationStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [CharZero F] [CharZero K] [Algebra F K]
    {C : Component F} {D : Component K} (l : ComponentLocalization C D)
    (x s : C.points) (t : D.points),
    C.HasSemisimplePart x s → D.HasSemisimplePart (l.onPoints x) t → l.onPoints s = t

end Langlands.Stabilization.Geometric
