import Langlands.GroupScheme.Rational.SemisimpleOrderEstimate
import Langlands.GroupScheme.Rational.SemisimpleTorusOrderProof
import Langlands.GroupScheme.Rational.BruhatFirstOrderProof
import Langlands.GroupScheme.Rational.PermutationOrderBound
import Langlands.GroupScheme.Rational.FiniteFieldQuasiSplit
import Langlands.GroupScheme.Rational.QuasiSplitMaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicConjugacyAssembly
import Langlands.GroupScheme.Rational.TorusGeneratedEnvelopeAlgebraicClosureInfiniteReduction

/-! # Uniform order estimate for semisimple groups over finite fields -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- The term of order `1/q` in the normalized Bruhat sum cancels the
linear term of the torus determinant for every semisimple group. -/
theorem semisimpleOrderEstimate : SemisimpleOrderEstimateStatement.{u} := by
  intro d
  obtain ⟨C, hC, hbound⟩ := PermutationOrder.uniform_bound d
  refine ⟨C, hC, ?_⟩
  intro k _ _ G _ hG hd
  subst d
  have hred := hG.isConnectedReductive
  let : Smooth G.X.hom := hred.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  obtain ⟨S, i, hi⟩ := exists_maximalSplitTorus G
  obtain ⟨T, j, f, hj, hf⟩ := EnvelopeInfiniteReduction.exists_isMaximalTorus_factor
    G i hi.1.1.isTorus hi.1.2
  have hc := quasiSplitMaximalTorusCentralizer k G (finiteFieldQuasiSplit k G hred)
    T S j i f hj hi hf
  let : IsAffineHom T.toGrp.X.hom := hj.2.1.isAffineHom
  obtain ⟨ν, hν⟩ := hi.1.1.exists_genericCocharacter i
  have hr : Lie.dimension T.toGrp ≤ Lie.dimension G := by
    rw [dimension_eq_of_torusCentralizer i hred hi ν hν j hc]
    exact Nat.le_add_left _ _
  obtain ⟨E, hE, hE', heq⟩ := bruhatFirstOrder k G hred S T i hi j hj hc ν hν
  obtain ⟨σ, hσ, hdet⟩ := semisimpleTorusOrder k G hG S T i hi j hj hc ν hν
  rw [heq, hdet, ← hσ]
  exact hbound _ hr σ (Nat.card k) E Nat.card_pos hE hE'

end Langlands.GroupScheme
