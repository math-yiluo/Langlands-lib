import Langlands.Stabilization.Ordinary.Local.FullPlaceCopies
import Langlands.GroupScheme.Torus.CocharacterFieldTransport

/-! # Preserving a local extension while splitting a global torus -/

open AlgebraicGeometry Langlands.GroupScheme
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- Given a torus split over the upper completion at a full place, enlarge
both number fields to obtain a splitting extension with the same completions.
The upper field is the compositum and the relative degree stays unchanged. -/
def TorusSplittingModelStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (P : FullCompletion F E)
    (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    IsSplitTorus ((CommGroupScheme.baseChange
      (algebraBaseMap F (P.w.1.adicCompletion E))).obj T).toGrp →
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (_ : Algebra F K)
      (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : Algebra K L)
      (_ : Algebra E L) (_ : IsScalarTower F K L) (_ : IsScalarTower F E L) (_ : IsGalois K L),
      IntermediateField.adjoin K (Set.range (algebraMap E L)) = ⊤ ∧
      Module.finrank K L = Module.finrank F E ∧
      IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp ∧
      ∃ Q : FullCompletion K L, P.IsCopy Q

end Langlands.Stabilization.Ordinary.Local
