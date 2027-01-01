import Langlands.Endoscopy.Cover.Levi.RootPartition
import Langlands.Endoscopy.MW.BasedTransport
import Langlands.GroupScheme.HomConjugacy
import Langlands.GroupScheme.Reductive.QuasiSplit
import Mathlib.FieldTheory.IsSepClosed

/-! # Quasi-split transfer of a twisted Levi inclusion -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u

/-- Lemma 6.1.4 with the ambient twist retained, including transfer of a
chosen maximal torus as a separate conclusion. -/
def LeviQuasiSplitTransferStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (M G : GroupScheme (Spec (CommRingCat.of F))) (i : M ⟶ G), IsTwistedLevi i →
    let B := GroupScheme.baseChange (algebraBaseMap F K)
    (∃ (G₀ : GroupScheme (Spec (CommRingCat.of F))) (ξ : B.obj G₀ ≅ B.obj G),
      IsQuasiSplit G₀ ∧ MW.InnerGalois ξ) ∧
    ∀ (G₀ : GroupScheme (Spec (CommRingCat.of F))) (ξ : B.obj G₀ ≅ B.obj G),
      IsQuasiSplit G₀ → MW.InnerGalois ξ →
      (∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ M),
        IsMaximalTorus j → ∃ j₀ : S.toGrp ⟶ G₀, IsMaximalTorus j₀ ∧
          HomConjugate (B.map (j ≫ i) ≫ ξ.inv) (B.map j₀)) ∧
      ∃ (g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ (B.obj G₀).X)
        (M₀ : GroupScheme (Spec (CommRingCat.of F))) (i₀ : M₀ ⟶ G₀) (φ : B.obj M₀ ≅ B.obj M),
        let ξ' := (B.obj G₀).innerIso g ≪≫ ξ
        IsTwistedLevi i₀ ∧ IsQuasiSplit M₀ ∧ MW.InnerGalois ξ' ∧ MW.InnerGalois φ ∧
          B.map i₀ ≫ ξ'.hom = φ.hom ≫ B.map i

end Langlands.Endoscopy.Cover
