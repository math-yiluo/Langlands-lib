import Langlands.GroupScheme.Derived.RepresentabilityProof
import Langlands.GroupScheme.Rational.NumberFieldSplitTypeE7CartanFaceVanishingReduction
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE6VanishingProof
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE7CyclicReduction
import Langlands.GroupScheme.Rational.QuasiSplitTypeE7Splitting
import Langlands.GroupScheme.Rational.SplitLineCentralizerCartanFace
import Langlands.GroupScheme.Rational.SplitReductiveCocycleDerivedReduction
import Langlands.GroupScheme.Reductive.SplitPinningExistenceProof

/-! # Cocycle vanishing for split-line centralizers in quasi-split `E_7` -/

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false in
/-- Every cocycle of the centralizer of a closed split line in a quasi-split simply
connected group of type `E_7` over a totally complex number field is trivial on
its finite Galois field cover. -/
theorem numberFieldTotallyComplexTypeE7SplitLineCentralizerVanishing :
    NumberFieldTotallyComplexTypeE7SplitLineCentralizerVanishingStatement.{u} := by
  intro K _ _ _ G _ _ d e hsc _ hcart hqs ν hν C j hj _ hrep M _ _ _ _ τ
  obtain ⟨T, t, hT, ht⟩ := quasiSplitTypeE7Splitting K G d e hsc hcart hqs
  obtain ⟨p⟩ := splitPinningExistence K G hqs.isConnectedReductive T hT t ht
  obtain ⟨v, hv⟩ := d.exists_cartanEquiv_of_splitPinning p
  let numbering := v.symm.trans e
  have hp (a b : p.base.support) :
      p.rootDatum.pairing a.val b.val = CartanMatrix.E 7 (numbering a) (numbering b) := by
    simpa only [numbering, Equiv.trans_apply, Equiv.apply_symm_apply] using
      (hv (v.symm a) (v.symm b)).trans (hcart (v.symm a) (v.symm b))
  let : IsAffineHom C.X.hom := hj.isAffineHom
  let : LocallyOfFiniteType C.X.hom := hj.locallyOfFiniteType
  obtain ⟨D, i, hDa, hDf, hi⟩ := derivedSubgroupRepresentability K C
  let : IsAffineHom D.X.hom := hDa
  let : LocallyOfFiniteType D.X.hom := hDf
  obtain ⟨hC, hCsplit, hD, q, f, hpair, hproper⟩ :=
    splitLineCentralizerCartanFace K G C D p hsc ν hν j hrep i hi
  let g := f.trans numbering.toEmbedding
  have hg : ¬ Function.Surjective g := by
    intro hs
    apply hproper
    intro a
    obtain ⟨b, hb⟩ := hs (numbering a)
    exact ⟨b, numbering.injective hb⟩
  have hq (a b : q.base.support) :
      q.rootDatum.pairing a.val b.val = CartanMatrix.E 7 (g a) (g b) :=
    (hpair a b).trans (hp (f a) (f b))
  have hE₆ : NumberFieldTotallyComplexQuasiSplitInnerTypeE6VanishingStatement.{u} :=
    fun F _ _ hF H _ _ dH eH hscH habsH hcartH _ _ L _ _ _ _ ξ =>
      numberFieldTotallyComplexTypeE6Vanishing F hF H dH eH hscH habsH hcartH L ξ
  exact splitReductiveCocycleDerivedReduction K M C D i hC hCsplit hi
    (numberFieldSplitTypeE7CartanFaceVanishingReduction hE₆ K D q g hD hg hq M) τ

end Langlands.GroupScheme
