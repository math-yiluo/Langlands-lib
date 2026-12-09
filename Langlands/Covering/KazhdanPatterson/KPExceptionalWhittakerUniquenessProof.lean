import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerDimensionProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerOrbitCount
import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerUniquenessStatement

/-! # Kazhdan–Patterson, Corollary I.3.6 -/

namespace Langlands.KazhdanPatterson

universe u

/-- Theorem I.3.5 and the singleton orbit-image criterion imply Corollary I.3.6. -/
theorem kpExceptionalWhittakerUniqueness_of_dimension
    (hdim : KPExceptionalWhittakerDimensionStatement.{u}) :
    KPExceptionalWhittakerUniquenessStatement.{u} := by
  intro F _ _ _ _ r n _ hr hζ hn H hH c hc ψ hψ hunit hA σ hσ
    D ε P hP g hg U μ hμ I hI ψadd
  rw [hdim F r n hζ hn H hH c hc ψ hψ hunit hσ D ε P hP g hg μ hμ I hI ψadd]
  exact_mod_cast kpFreeDotOrbitImageCount_eq_one_iff (r + 1) n c (by omega)

/-- Kazhdan–Patterson, Corollary I.3.6: let `F` be a nonarchimedean local field containing a
primitive `n`-th root of unity with `|n|_F = 1` (the residue characteristic does not divide `n`).
For `0 < r`, the space of Whittaker functionals on the exceptional representation of the
parameter-`c` `n`-fold cover of `GL_{r+1}(F)`, built from the Hilbert symbol or its inverse, is
one dimensional exactly when `r + 2 = n` and `(n : ℤ) ∣ 2 * (c + 1)`, or `r + 1 = n`. -/
theorem kpExceptionalWhittakerUniqueness : KPExceptionalWhittakerUniquenessStatement.{u} :=
  kpExceptionalWhittakerUniqueness_of_dimension kpExceptionalWhittakerDimension

end Langlands.KazhdanPatterson
