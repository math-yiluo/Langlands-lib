import Langlands.GroupScheme.Derived.RepresentabilityProof
import Langlands.GroupScheme.Rational.NumberFieldSplitTypeE8CartanFaceVanishingReduction
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8CyclicReduction
import Langlands.GroupScheme.Rational.QuasiSplitTypeE8Splitting
import Langlands.GroupScheme.Rational.SplitLineCentralizerCartanFace
import Langlands.GroupScheme.Rational.SplitReductiveCocycleDerivedReduction
import Langlands.GroupScheme.Reductive.SplitPinningExistenceProof

/-!
# Cocycle vanishing for split-line centralizers in quasi-split `E_8`

Over a totally complex number field, the cocycles of the centralizer of a closed copy of
`𝔾_m` in a quasi-split simply connected group of type `E_8` are trivial on finite Galois
field covers (`NumberFieldTotallyComplexTypeE8SplitLineCentralizerVanishingStatement`),
provided that the cocycles of inner quasi-split groups of type `E_6` and of quasi-split
groups of type `E_7` are. This is
`NumberFieldTotallyComplexTypeE8SplitLineCentralizerVanishingReductionStatement`, proved by
`numberFieldTotallyComplexTypeE8SplitLineCentralizerVanishing_of_lowerRank`.
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.GroupScheme

/-- Vanishing for inner quasi-split groups of type `E_6` and for quasi-split groups of
type `E_7` over totally complex number fields implies that every cocycle of the
centralizer of a closed copy of `𝔾_m` in a quasi-split simply connected group of type
`E_8` over a totally complex number field is trivial on its finite Galois field cover. -/
def NumberFieldTotallyComplexTypeE8SplitLineCentralizerVanishingReductionStatement : Prop :=
  NumberFieldTotallyComplexQuasiSplitInnerTypeE6VanishingStatement.{u} →
    NumberFieldTotallyComplexTypeE7Statement.{u} →
    NumberFieldTotallyComplexTypeE8SplitLineCentralizerVanishingStatement.{u}

set_option backward.isDefEq.respectTransparency false in
/-- Proof of `NumberFieldTotallyComplexTypeE8SplitLineCentralizerVanishingReductionStatement`:
the group is split, the derived subgroup of the centralizer is simply connected and split
with Cartan matrix on a proper set of vertices of `E_8`, its cocycles vanish by the
Cartan-face reduction, and the cocenter of the centralizer is a split torus. -/
theorem numberFieldTotallyComplexTypeE8SplitLineCentralizerVanishing_of_lowerRank :
    NumberFieldTotallyComplexTypeE8SplitLineCentralizerVanishingReductionStatement.{u} := by
  intro hE₆ hE₇ K _ _ _ G _ _ d e hsc _ hcart hqs ν hν C j hj _ hrep M _ _ _ _ τ
  obtain ⟨T, t, hT, ht⟩ := quasiSplitTypeE8Splitting K G d e hsc hcart hqs
  obtain ⟨p⟩ := splitPinningExistence K G hqs.isConnectedReductive T hT t ht
  obtain ⟨v, hv⟩ := d.exists_cartanEquiv_of_splitPinning p
  let numbering := v.symm.trans e
  have hp (a b : p.base.support) :
      p.rootDatum.pairing a.val b.val = CartanMatrix.E 8 (numbering a) (numbering b) := by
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
      q.rootDatum.pairing a.val b.val = CartanMatrix.E 8 (g a) (g b) :=
    (hpair a b).trans (hp (f a) (f b))
  exact splitReductiveCocycleDerivedReduction K M C D i hC hCsplit hi
    (numberFieldSplitTypeE8CartanFaceVanishingReduction hE₆ hE₇ K D q g hD hg hq M) τ

end Langlands.GroupScheme
