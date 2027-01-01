import Langlands.Endoscopy.MW.BasedTransport
import Langlands.GroupScheme.HomConjugacy
import Langlands.GroupScheme.Reductive.QuasiSplit
import Mathlib.FieldTheory.IsSepClosed

/-! # Rational representatives of stable maximal torus embeddings -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u

/-- The maximal torus embedding theorem used in quasi-split transfer.
Conjugacy compares the parametrized embeddings of the given torus. -/
def LeviTorusTransferStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))), IsQuasiSplit G →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    let B := GroupScheme.baseChange (algebraBaseMap F K)
    ∀ e : B.obj T.toGrp ⟶ B.obj G,
      IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) e →
      (∀ σ : K ≃ₐ[F] K, HomConjugate e (Descent.pullHom (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) (galoisBaseMap_over F K σ) e)) →
      ∃ j : T.toGrp ⟶ G, IsMaximalTorus j ∧ HomConjugate e (B.map j)

end Langlands.Endoscopy.Cover
